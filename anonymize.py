# -*- coding: utf-8 -*-
"""
Обезличивание CIM-модели энергосистемы (XML / RDF).

Что делает программа:
  1. читает исходный XML-файл построчно (файл может быть очень большим);
  2. находит в нём текстовые элементы, где могут быть персональные данные и
     реальные названия энергообъектов;
  3. заменяет их на синтетические значения из справочников (имена, названия
     овощей и фруктов, страны);
  4. все замены запоминает в словарь (mapping.json) и сохраняет его рядом;
  5. записывает результат в новый XML-файл.

Запуск:
    python anonymize.py input.xml output.xml mapping.json

"""

import base64
import collections
import hashlib
import io
import json
import os
import random
import re
import sys
import zipfile

# ---------------------------------------------------------------------------
# 1. СПРАВОЧНИКИ
# ---------------------------------------------------------------------------

# Имена (из них получаются фамилия, имя, отчество, e-mail и название улицы)
MALE_NAMES = ["Александр", "Алексей", "Андрей", "Антон", "Артём", "Борис",
              "Вадим", "Василий", "Виктор", "Владимир", "Григорий", "Денис",
              "Дмитрий", "Евгений", "Егор", "Иван", "Игорь", "Кирилл",
              "Максим", "Михаил", "Никита", "Николай", "Олег", "Павел",
              "Пётр", "Роман", "Сергей", "Тимур", "Фёдор", "Юрий"]

FEMALE_NAMES = ["Александра", "Алина", "Анастасия", "Анна", "Валентина",
                "Валерия", "Варвара", "Вера", "Виктория", "Галина", "Дарья",
                "Евгения", "Екатерина", "Елена", "Елизавета", "Зоя", "Инна",
                "Ирина", "Кира", "Ксения", "Лариса", "Людмила", "Маргарита",
                "Марина", "Мария", "Наталья", "Нина", "Ольга", "Светлана",
                "Татьяна", "Юлия", "Яна"]

# Овощи и фрукты: существительное -> прилагательное (замена названий объектов)
FRUITS = [("яблоко", "Яблочная"), ("морковь", "Морковная"), ("свёкла", "Свекольная"),
          ("капуста", "Капустная"), ("огурец", "Огуречная"), ("помидор", "Помидорная"),
          ("тыква", "Тыквенная"), ("вишня", "Вишнёвая"), ("слива", "Сливовая"),
          ("груша", "Грушевая"), ("абрикос", "Абрикосовая"), ("персик", "Персиковая"),
          ("виноград", "Виноградная"), ("арбуз", "Арбузная"), ("дыня", "Дынная"),
          ("клубника", "Клубничная"), ("малина", "Малиновая"), ("смородина", "Смородиновая"),
          ("крыжовник", "Крыжовенная"), ("брусника", "Брусничная"), ("клюква", "Клюквенная"),
          ("ежевика", "Ежевичная"), ("гранат", "Гранатовая"), ("лимон", "Лимонная"),
          ("апельсин", "Апельсиновая"), ("мандарин", "Мандариновая"),
          ("нектарин", "Нектариновая"), ("банан", "Банановая"), ("ананас", "Ананасная"),
          ("сельдерей", "Сельдеревая"), ("петрушка", "Петрушечная"), ("укроп", "Укропная"),
          ("шпинат", "Шпинатная"), ("щавель", "Щавелевая"), ("лук", "Луковая"),
          ("чеснок", "Чесноковая"), ("редис", "Редисовая"), ("брюква", "Брюквенная"),
          ("баклажан", "Баклажанная"), ("кабачок", "Кабачковая"), ("перец", "Перечная"),
          ("кукуруза", "Кукурузная"), ("горох", "Гороховая"), ("фасоль", "Фасолевая"),
          ("чечевица", "Чечевичная"), ("миндаль", "Миндальная"), ("орех", "Ореховая"),
          ("каштан", "Каштановая"), ("кокос", "Кокосовая"), ("оливка", "Оливковая"),
          ("хрен", "Хреновая"), ("пастернак", "Пастернаковая"), ("кориандр", "Кориандровая"),
          ("мята", "Мятная"), ("розмарин", "Розмариновая"), ("барбарис", "Барбарисовая"),
          ("шиповник", "Шиповниковая"), ("рябина", "Рябиновая"), ("маслина", "Маслинная")]

# Синтетические страны и «уточняющие» слова для уникальных названий
COUNTRIES = [("Вердания", "Verdania"), ("Марляндия", "Marlandia"),
             ("Орловия", "Orlovia"), ("Беренгия", "Berengia"),
             ("Кастелия", "Kastelia"), ("Соландия", "Solandia"),
             ("Альвания", "Alvania"), ("Нордавия", "Nordavia"),
             ("Террания", "Terrania"), ("Ливония", "Livonia")]

# Служебные слова адреса: по ним не сравниваем улицы
ADDRESS_WORDS = {"street", "str", "avenue", "ave", "rue", "road", "lane",
                 "улица", "ул", "переулок", "проспект", "проезд", "шоссе",
                 "бульвар", "площадь", "набережная", "тупик", "аллея"}


def street_core(text):
    """«Yablochnaya Street», «ул Yablochnaya» -> «Yablochnaya» (без служебных слов)."""
    words = [w for w in re.findall(r"[^\W\d_]+", text, re.UNICODE)
             if w.lower() not in ADDRESS_WORDS]
    return " ".join(words)


QUALIFIERS = ["Новая", "Верхняя", "Нижняя", "Красная", "Зелёная", "Белая",
              "Дальняя", "Тихая", "Малая", "Большая", "Старая", "Светлая"]

# Слова технического языка модели: их НЕ заменяем (иначе модель станет нечитаемой)
TECH_WORDS = set("""
sub substation station ktp tp rp pp ps ohl ohcl cl vl kvl cable line feeder
bay bus busbar section switchgear panel cabinet breaker disconnector switch
isolator fuse arrester surge trap transformer autotransformer winding tap
changer ratio phase terminal connectivity node equipment container voltage
level base nominal current power reactive active load generation consumer
source limit limits set sets emergency warning alert normal reserve main
imax umax umin tmax pmin pmax qmin qmax rated max min value values control
area region district network networks electrical north south west east center
centre central upper lower high low medium hv mv lv protection protected
relay recloser automation meter metering point usage service location address
street town country state province building suite house flat office room floor
measurement measurements analog discrete signal remote unit points command
commands expression formula calculated operator processed copied rapid bus
indirect partition configuration aux auxiliary supply neutral grounding
ground temperature oil water air cooling heating pressure flow level defect
violation relevance severity contingency significance category type kinds
kind class role organisation organization department departments person
persons staff position shift journal record template templates folder node
root group element elements view diagram diagrams scheme schemes description
note notes comment comments marker icon icons image images blob storage file
document attachment attachments log logs event events stage stages step
steps setpoint time delay characteristic curve table conductor jumper length
resistance reactance impedance series parallel twin branch circuit circuits
wire info overhead gear energy schedule hydro steam nuclear wind solar
turbine boiler generator generating plant reservoir spillway pumping pump
dairy combine elevator mill factory works zone grid flow weather penalty
reclosing automatic transfer shedding frequency regulating regulation
governor exciter synchronous machine rotating damper inertia damping petersen
coil shunt reactor compensator capacitor bank coupling filter dispatch
dispatcher operational authority safety confined space altitudinal order
orders request requests preparation repair execution approval supervisor
senior chief head deputy director engineer administration grid scheme
температурная ток напряжение защита зашита отключение включение пуск сброс
перегруз перегрев неисправность состояние положение режим работа контроль
управление сигнал сигналы диспетчерское оперативное аварийная событие ввод
вывод ветвь обмотка ошиновка перемычка заземление земля фаза секция шина
ячейка тележка дверь ключ пружина привод клапан датчик прибор реле
регистратор тумблер выключатель автомат разъединитель отделитель реклоузер
конденсатор генератор двигатель компрессор вентилятор фильтр насос линия
участок опора пролет мощность нагрузка потребление генерация потери расход
уровень давление вибрация обороты перепад зазор частота гармоника
несимметрия отклонение норма значение количество объём сумма разница
график параметры зависимости шаблоны типы заявка наряд допуск распоряжение
сообщение подтверждение принята сдана сдал принял выполнил осмотр проверка
готовность отсутствие наличие открытие закрытие фиксация вскрытие
устройство система комплекс панель шкаф щит блок блокировка нейтраль резерв
фидер питание подстанция трансформатор выпрямитель инвертор источник
потребитель сеть сети район улица дом квартира город объект оборудование
начальник заместитель директор старший дежурный инженер смена бригада
персонал согласно решением провести выполнить установить снять сообщил
отдал тревога пожар охранная низкий высокий износ изоляция связь канал
переключение операция команда сигнализация тест имитация статистика
иерархия организация общая прочие руководитель руководство штаб введен
введён вводится введение отмена отменен отменён отменено приказ приказе
указание указанием прошу необходимо требуется требуются срок сроки сроком
до дата даты числе согласно решением решения решение основании соответствии
выполнение проведение установка снятие подача отключен отключена включен
включена закрыт открыт исправен неисправен аварийный технологический
нарушение нарушений замечание замечаний предложение предложения контроль
ответственный исполнитель исполнители заказчик подрядчик договор контракт
согласование утверждение подпись подписал подписан отправил получил
письмо письма уведомление уведомления обращение заявки заявка
электроустановка электроустановки присоединение присоединения
выключатель выключателя выключатели трансформатор трансформатора
подстанции подстанция узла узел фидера фидер вводы выводы обмотки обмотка
кабельная кабельные воздушная воздушные опоры опора пролеты пролет
фазный фазные нулевой защитный заземляющий токоведущий шинный секционный
измерение измерения показания показание учета учет потребления тариф
тарифы норматив нормативы потеря потери переток перетоки
участок участки очередь очереди этап этапы пусконаладка наладка
ремонт ремонта техническое обслуживание осмотр осмотра диагностика
испытание испытания проверка проверки поверка калибровка
схема схемах схемы график графика графики таблица таблицы
приложение приложения раздел разделы пункт пункты примечание примечания
пояснение пояснения комментарий комментарии статус состояния состояние
значение значения параметр параметры характеристика характеристики
предел пределы диапазон диапазоны отклонение допуск погрешность
жилой нежилой административный производственный бытовой абонент
потребители потребитель физическое юридическое лицо лица
мужской женский возраст дети льгота льготы субсидия субсидии
платеж платежи задолженность задолженности начисление оплата
лицевой счет лицевого счета приборы учета счетчик счетчики
дом домов корпус строение владение помещение квартира офис
улица проспект переулок проезд шоссе бульвар площадь набережная
город поселок деревня село район область край республика
штаба штабе штабу штабом дома дому доме года году годом году сутки смену
акта акте актом заявку заявкой предписание предписания распоряжении
""".split())

# Слова, которые нельзя путать с именами собственными (совпадают с обычными)
# Названия предприятий (factory, dairy, combine, ...) не являются техническими
# терминами и должны заменяться в составе наименований объектов и организаций.
TECH_WORDS -= {"factory", "dairy", "combine", "elevator", "mill", "works"}
FORCE_NAME_WORDS = {"factory", "elevator", "works"}

NOT_NAMES = {"tonga", "baba", "grant", "logan", "ice", "fall", "winter",
             "summer", "board", "mali", "урала", "волги", "сибири", "коми"}

LEGAL_FORMS = {"LLC", "LTD", "INC", "JSC", "OJSC", "CJSC", "PJSC", "PLC",
               "CO", "CORP", "IP", "MP", "GP", "SUE", "MUE", "FSUE",
               "ООО", "ОАО", "ЗАО", "ПАО", "АО", "ИП", "МУП", "ГУП", "ФГУП", "МП"}

# ---------------------------------------------------------------------------
# 2. ВСПОМОГАТЕЛЬНЫЕ ФУНКЦИИ
# ---------------------------------------------------------------------------

SEED = "hackathon-2026"          # одинаковый SEED -> одинаковый результат


def translit(text):
    """Русские буквы -> латиница (чтобы имена выглядели как в модели)."""
    table = {"а": "a", "б": "b", "в": "v", "г": "g", "д": "d", "е": "e",
             "ё": "yo", "ж": "zh", "з": "z", "и": "i", "й": "y", "к": "k",
             "л": "l", "м": "m", "н": "n", "о": "o", "п": "p", "р": "r",
             "с": "s", "т": "t", "у": "u", "ф": "f", "х": "kh", "ц": "ts",
             "ч": "ch", "ш": "sh", "щ": "shch", "ъ": "", "ы": "y", "ь": "",
             "э": "e", "ю": "yu", "я": "ya"}
    out = []
    for ch in text:
        low = ch.lower()
        if low in table:
            piece = table[low]
            out.append(piece.capitalize() if ch.isupper() else piece)
        else:
            out.append(ch)
    return "".join(out)


def is_cyrillic(text):
    return any("а" <= ch.lower() <= "я" or ch.lower() == "ё" for ch in text)


def choose(items, key):
    """Детерминированный выбор элемента списка по строке key."""
    h = hashlib.md5((SEED + "|" + key.lower()).encode("utf-8")).hexdigest()
    return items[int(h, 16) % len(items)]


def surname_of(name, female):
    """Иван -> Иванов / Иванова."""
    if name.lower().endswith("й"):
        base = name[:-1]
        return base + ("ева" if female else "ев")
    if name.lower()[-1:] in ("а", "я"):
        base = name[:-1]
        return base + ("ина" if female else "ин")
    base = name.replace("ё", "е")
    return base + ("ова" if female else "ов")


def patronymic_of(name, female):
    """Иван -> Иванович / Ивановна."""
    low = name.lower()
    if low.endswith("ия") and female:
        return name[:-1] + "евна"
    if low.endswith("й"):
        return name[:-1] + ("евна" if female else "евич")
    if low[-1:] in ("а", "я"):
        return name[:-1] + ("ична" if female else "ич")
    base = name.replace("ё", "е")
    return base + ("овна" if female else "ович")


def gender_of(text):
    """Определяем пол по окончанию фамилии: ...ова/...ина/...ская - женский."""
    low = text.lower().strip()
    for end in ("ова", "ева", "ёва", "ина", "ская", "цкая", "ovа", "ova", "eva", "ina"):
        if low.endswith(end):
            return "f"
    return "m"


# ---------------------------------------------------------------------------
# 3. ГЕНЕРАЦИЯ СИНТЕТИЧЕСКИХ ЗНАЧЕНИЙ
# ---------------------------------------------------------------------------

class Generator:
    """Выдаёт синтетические значения и запоминает их в словарях замен.

    vocab - словарь имён собственных, собранный на первом проходе:
    слова, которые в модели пишутся с большой буквы чаще, чем с маленькой,
    и не являются техническими обозначениями.
    """

    def __init__(self, vocab):
        self.vocab = vocab
        self.persons = {}      # исходное ФИО -> синтетическое ФИО
        self.tokens = {}       # исходное слово -> название (прилагательное)
        self.numbers = {}      # исходное число -> новое число
        self.streets = {}      # исходная улица -> синтетическая улица
        self.countries = {}    # исходная страна -> синтетическая страна
        self.used_names = set()
        self.used_streets = set()
        self.used_numbers = {}
        self.used_fio = set()    # уже выданные ФИО (чтобы не было повторов)
        self.places = {}         # страны и улицы (поиск без учёта регистра)

    # --- люди -----------------------------------------------------------
    def person(self, original):
        """'Ivanov Ivan Ivanovich' -> 'Petrov Petr Petrovich'.

        Пол сохраняется (по окончанию исходной фамилии), само ФИО берётся из
        справочника имён; повторов среди разных людей не допускаем.
        """
        if original in self.persons:
            return self.persons[original]
        female = gender_of(original.split()[0]) == "f"
        pool = FEMALE_NAMES if female else MALE_NAMES
        first = choose(pool, "name|" + original)
        fio = None
        for attempt in range(1, 300):
            base = choose(pool, "family|%s|%d" % (original, attempt))
            surname = surname_of(base, female)
            patronymic = patronymic_of(base, female)
            candidate = " ".join([translit(surname), translit(first),
                                  translit(patronymic)])
            if candidate not in self.used_fio:
                fio = candidate
                break
        if fio is None:
            fio = " ".join([translit(surname_of(first, female)), translit(first),
                            translit(patronymic_of(first, female))])
            if fio in self.used_fio:
                fio = fio + "-%d" % len(self.used_fio)
        self.used_fio.add(fio)
        self.persons[original] = fio
        return fio

    # --- названия объектов / организаций --------------------------------
    def adjective(self, word, cyrillic=False):
        """Слово -> прилагательное от овоща/фрукта: Kokosovaya -> Yablochnaya."""
        if word in self.tokens:
            return self.tokens[word]
        _, adj = choose(FRUITS, word)
        base = adj if (cyrillic or is_cyrillic(word)) else translit(adj)
        cyr = cyrillic or is_cyrillic(word)
        # если такое название уже занято - добавляем уточняющее слово,
        # а если и оно занято, то номер: Морковная -> Новая Морковная -> Морковная-2
        name = base
        if name in self.used_names:
            qual = choose(QUALIFIERS, "qual|" + word)
            name = (qual + " " + base) if cyr else (translit(qual) + " " + base)
            if name in self.used_names:
                number = 2
                name = "%s-%d" % (base, number)
                while name in self.used_names:
                    number += 1
                    name = "%s-%d" % (base, number)
        self.used_names.add(name)
        self.tokens[word] = name
        return name

    def known(self, word):
        """Уже известная замена слова (точное совпадение) или None."""
        return self.tokens.get(word)

    def known_place(self, word):
        """Замена для стран и улиц - без учёта регистра."""
        return self.places.get(word.lower())

    def country(self, original):
        if original not in self.countries:
            ru, en = choose(COUNTRIES, original)
            value = ru if is_cyrillic(original) else en
            self.countries[original] = value
            self.places[original.lower()] = value    # чтобы нашлось в тексте
        return self.countries[original]

    def street(self, original):
        """'Yablochnaya Street' -> 'Ivanovskaya Street' (улица от имени).

        Название улицы определяется по её «ядру» (без слов Street/улица),
        поэтому «Yablochnaya Street» и «ул Yablochnaya» дают одну и ту же замену.
        """
        core = street_core(original)
        letters = re.sub(r"[^A-Za-zА-Яа-яЁё]", "", core)
        if len(letters) < 3:            # «h», «h.№ 61» - это не улица
            return original
        key = core.lower()
        if key not in self.streets:
            cyr = is_cyrillic(original)
            # подбираем свободное название улицы, чтобы не было коллизий
            for attempt in range(300):
                name = choose(MALE_NAMES, "street|%s|%d" % (key, attempt))
                core_new = surname_of(name, False) + "ская"
                value = (core_new + " улица") if cyr else (translit(core_new) + " Street")
                if value not in self.used_streets:
                    break
            self.used_streets.add(value)
            self.streets[key] = value
            # в названиях объектов слово Street уже стоит отдельно,
            # поэтому там подставляем только само название улицы
            self.places[key] = core_new if cyr else translit(core_new)
        return self.streets[key]

    def uuid(self, original):
        """UUID -> детерминированный UUID версии 4 с тем же форматом."""
        if original in self.numbers:
            return self.numbers[original]
        salt = 0
        while True:
            h = hashlib.md5((SEED + "|uuid|" + original + "|%d" % salt).encode("utf-8")).hexdigest()
            variant = "89ab"[int(h[16], 16) % 4]
            new = "%s-%s-4%s-%s%s-%s" % (h[:8], h[8:12], h[13:16], variant, h[17:20], h[20:32])
            if new.lower() != original.lower():
                break
            salt += 1
        self.numbers[original] = new
        return new

    def number(self, original):
        """Число-идентификатор -> другое число такой же длины (без повторов)."""
        if original in self.numbers:
            return self.numbers[original]
        rnd = random.Random(SEED + "|" + original)
        used = self.used_numbers.setdefault(len(original), set())
        new = None
        for _ in range(300):                     # 300 попыток найти свободный номер
            cand = "".join(str(rnd.randint(0, 9)) for _ in range(len(original)))
            if cand != original and cand not in used:
                new = cand
                break
        if new is None:
            # свободных номеров такой длины не осталось - берём на одну цифру больше
            used = self.used_numbers.setdefault(len(original) + 1, set())
            while True:
                cand = "".join(str(rnd.randint(0, 9)) for _ in range(len(original) + 1))
                if cand != original and cand not in used:
                    new = cand
                    break
        used.add(new)
        self.numbers[original] = new
        return new


# ---------------------------------------------------------------------------
# 4. ПРАВИЛА ОБРАБОТКИ ТЕКСТА
# ---------------------------------------------------------------------------

# Числа, которые НЕЛЬЗЯ менять: они часть технического смысла.
# Номера ЛЭП, ТП, ПС, опор, фидеров и дроби (3/105) сюда не входят:
# по требованиям ТЗ они подлежат замене. Сохраняются напряжения (включая
# соотношения 35/10 кВ), единицы измерения, сечения кабелей, даты и время.
PROTECT = [
    re.compile(r"\d+(?:[.,]\d+)?(?:\s*/\s*\d+(?:[.,]\d+)?)+\s*"
               r"(?:kV|кВ|kW|кВт|MW|МВт|MVA|МВА|V|В|A|А)\b", re.I),
    re.compile(r"\d+(?:[.,]\d+)?\s*(?:kV|кВ|kW|кВт|MW|МВт|MVA|МВА|"
               r"Hz|Гц|V|В|A|А|%|мм|mm|км|шт)\b", re.I),
    re.compile(r"\b\d+[хxX*]\d+\b"),                      # кабель 3х185
    re.compile(r"\b\d+[.,]\d+\b"),                       # 10.00, 0,4
    re.compile(r"\b\d{4}-\d{2}-\d{2}\b"),                # даты
    re.compile(r"\b\d{1,2}:\d{2}\b"),                    # время
    re.compile(r"&#(?:x[0-9a-fA-F]+|\d+);"),             # XML-сущности &#13;
]

WORD_RE = re.compile(r"[^\W\d_][\w'’\-]*", re.UNICODE)
UUID_RE = re.compile(r"\b[0-9a-fA-F]{8}-[0-9a-fA-F]{4}-[0-9a-fA-F]{4}-"
                     r"[0-9a-fA-F]{4}-[0-9a-fA-F]{12}\b")
ENTITY_RE = re.compile(r"&(?:[A-Za-z][A-Za-z0-9]+|#\d+|#x[0-9a-fA-F]+);")

LEGAL_RE = re.compile(
    r"^\s*(ООО|ОАО|ЗАО|ПАО|АО|ИП|МУП|ГУП|ФГУП|МП|LLC|Ltd\.?|Inc\.?|JSC|OJSC|"
    r"CJSC|PJSC|PLC|IP|MP|GP|Co\.)\b", re.IGNORECASE)

EMAIL_RE = re.compile(r"[\w.+-]+@[\w-]+\.[\w.-]+")
PHONE_RE = re.compile(r"(?:\+7|\b8)[\s\-()]*\d{3}[\s\-()]*\d{3}[\s\-]*\d{2}[\s\-]*\d{2}\b")
INITIALS_RE = re.compile(r"\b[А-ЯЁA-Z]\.\s*[А-ЯЁA-Z]\.")


# Технические слова в русском языке стоят в тексте в разных падежах
# («защита», «защиты», «защиту»), поэтому сравниваем по началу слова.
# Ограничиваем длину, чтобы основа не укрывала длинные названия.
TECH_STEMS = {}
for _w in TECH_WORDS:
    if len(_w) >= 6:
        _stem = _w[:6]
        if len(_w) > TECH_STEMS.get(_stem, 0):
            TECH_STEMS[_stem] = len(_w)

# Организации, которые обязаны быть заменены (иначе это утечка)
FORCE_REPLACE = {"ЕЭСК", "МРСК", "ФСК", "СОЕЭС", "ХЭС", "МОЭСК", "ЛОЭСК",
                 "ЭСК", "СНТ", "ТСЖ", "УК", "ЖКХ", "ОРР"}


def is_keep(word):
    """Это техническое слово / обозначение, его не трогаем."""
    w = word.strip(".,;:()[]«»\"'")
    if not w:
        return True
    if w.upper() in FORCE_REPLACE:              # организации из FORCE_REPLACE - это названия
        return False
    if any(ch.isdigit() for ch in w):           # T-1, VL-10, f.05
        return True
    if re.match(r"^[A-ZА-ЯЁ]{3,}[a-zа-яё]", w):  # марки кабеля
        return True
    if w.isupper() and len(w) <= 6:             # OHL, ОЗЗ, РВА
        return True
    if len(w) < 3:
        return True
    if w.lower() in TECH_WORDS:                 # Sub, Voltage, защита, линия
        return True
    _max = TECH_STEMS.get(w.lower()[:6])
    if _max and len(w) <= _max + 3:             # защита/защиты/защиту
        return True
    return False


def split_glued(piece, vocab):
    """«kVYablochnaya» или «YablochnayaTop»: отделяем приклеенное техническое слово
    от названия. Возвращает (до, название, после) или None."""
    low = piece.lower()
    cyr = is_cyrillic(piece)

    def tech_edge(part):
        # «кВ» в «кВЯблочная», «ПС» в «ПСЯблочная» - технический префикс;
        # длинное окончание прилагательного техническим не является.
        return (len(part) <= 3 or any(ch.isupper() for ch in part)
                or part.lower() in TECH_WORDS)

    for i in range(1, len(piece) - 4):          # название в конце слова
        if low[i:] in vocab:
            if cyr and not tech_edge(piece[:i]):
                continue
            return piece[:i], piece[i:], ""
    for i in range(len(piece) - 4, 0, -1):      # название в начале слова
        if low[:i] in vocab:
            if cyr and not tech_edge(piece[i:]):
                continue
            return "", piece[:i], piece[i:]
    return None


def replace_word(word, gen):
    """Одно слово. Внутри слова отдельно обрабатываются части через дефис и
    «приклеенные» цифры: «Yablochnaya-220» и «Yablochnaya230» -> «Granatovaya-220».

    Заменяем только слова из словаря имён собственных (gen.vocab); обычные
    слова языка, цифры и технические обозначения остаются как были.
    """
    result = []
    for chunk in re.split(r"([\-_/])", word):           # разделители сохраняем
        if not chunk or chunk in ("-", "_", "/"):
            result.append(chunk)
            continue
        for piece in re.findall(r"[^\W\d_]+|\d+|\W+", chunk, re.UNICODE):
            if not piece.isalpha() or is_keep(piece):
                result.append(piece)
            elif (piece.upper() in FORCE_REPLACE or piece.lower() in gen.vocab
                  or gen.known_place(piece)):
                known = gen.known(piece) or gen.known_place(piece)
                result.append(known if known else gen.adjective(piece, is_cyrillic(piece)))
            else:
                parts = split_glued(piece, gen.vocab)
                if parts is None:
                    result.append(piece)            # обычное слово - не трогаем
                else:                               # kV + Yablochnaya
                    before, name, after = parts
                    result.append(before + gen.adjective(name, is_cyrillic(name)) + after)
    return "".join(result)


def replace_tokens(value, gen):
    """Проходим по словам и заменяем собственные имена на прилагательные.

    UUID не трогаем: иначе случайный набор hex-букв внутри идентификатора
    может совпасть со словом из словаря и сломать формат. XML-сущности
    (&apos;, &quot;, &lt; и т.п.) тоже сохраняем целиком.
    """
    protected = {}

    def stash(m):
        key = chr(0xE000 + len(protected))
        protected[key] = m.group(0)
        return key

    text = UUID_RE.sub(stash, value)
    text = ENTITY_RE.sub(stash, text)
    result = []
    last = 0
    for m in WORD_RE.finditer(text):
        result.append(text[last:m.start()])
        result.append(replace_word(m.group(0), gen))
        last = m.end()
    result.append(text[last:])
    result = "".join(result)
    for key, original in protected.items():
        result = result.replace(key, original)
    return result


def anonymize_text(value, gen):
    """Свободный текст: маскируем e-mail, телефон, инициалы, числа и имена."""
    text = EMAIL_RE.sub("&lt;email&gt;", value)
    text = PHONE_RE.sub("&lt;phone&gt;", text)
    text = INITIALS_RE.sub("&lt;initials&gt;", text)
    return replace_tokens(replace_numbers(text, gen), gen)


def replace_numbers(text, gen, protect=True):
    """Меняем числа-идентификаторы, не задевая напряжения, режимы и т.п.

    UUID заменяются целиком на детерминированные UUID версии 4: замена
    отдельных цифр нарушала бы длину и формат идентификатора.
    """
    uuids = {}

    def stash(m):
        key = chr(0xE000 + len(uuids))
        uuids[key] = gen.uuid(m.group(0))
        return key

    text = UUID_RE.sub(stash, text)
    spans = []
    if protect:
        for rx in PROTECT:
            for m in rx.finditer(text):
                spans.append([m.start(), m.end()])
    if not spans:
        result = re.sub(r"\d+", lambda m: gen.number(m.group(0)), text)
    else:
        # найденные «защищённые» куски могут пересекаться - склеиваем их
        spans.sort()
        merged = [spans[0]]
        for a, b in spans[1:]:
            if a <= merged[-1][1]:
                merged[-1][1] = max(merged[-1][1], b)
            else:
                merged.append([a, b])

        result, last = [], 0
        for a, b in merged:
            piece = text[last:a]
            result.append(re.sub(r"\d+", lambda m: gen.number(m.group(0)), piece))
            result.append(text[a:b])
            last = b
        tail = text[last:]
        result.append(re.sub(r"\d+", lambda m: gen.number(m.group(0)), tail))
        result = "".join(result)
    for key, value in uuids.items():
        result = result.replace(key, value)
    return result


def anonymize_fio(value, gen):
    """ФИО физлица -> синтетическое ФИО."""
    parts = value.split()
    if len(parts) < 2:
        # логин сотрудника: ck11user5 -> 'Ivanov Ivan'
        fio = gen.person(value)
        return " ".join(fio.split()[:2])
    fio = gen.person(value)
    if len(parts) == 2:
        return " ".join(fio.split()[:2])
    return fio


def anonymize_legal(value, gen):
    """'LLC ROMASHKA' -> 'LLC <прилагательное> <прилагательное> ...'.

    Организационно-правовая форма сохраняется, остальные слова названия
    заменяются, включая аббревиатуры и слова с цифрами (цифры заменяются
    отдельно с сохранением длины).
    """
    m = LEGAL_RE.match(value)
    form = value[:m.end()].strip() if m else ""
    rest = value[m.end():].strip() if m else value
    if not rest:
        return value
    entities = {}

    def stash(m):
        key = chr(0xE000 + len(entities))
        entities[key] = m.group(0)
        return key

    rest = ENTITY_RE.sub(stash, rest)
    rest = replace_numbers(rest, gen)
    out = []
    for piece in re.split(r"(\s+)", rest):
        if not piece:
            continue
        if not piece.strip():
            out.append(piece)
            continue
        if piece.strip(".").upper() in LEGAL_FORMS:
            out.append(piece)
            continue
        new = re.sub(
            r"[^\W\d_]+",
            lambda mm: gen.adjective(mm.group(0), is_cyrillic(mm.group(0))),
            piece,
        )
        out.append(new.upper() if piece.isupper() else new)
    result = (form + " " + "".join(out)).strip()
    for key, original in entities.items():
        result = result.replace(key, original)
    return result


def anonymize_address(tag, value, gen):
    """Адрес: улица, страна, район, номер дома."""
    if tag == "cim:TownDetail.country":
        return gen.country(value)
    if tag == "cim:StreetDetail.name":
        return gen.street(value)
    if tag == "cim:TownDetail.name":
        return gen.adjective(value, is_cyrillic(value))
    if tag == "cim:TownDetail.stateOrProvince":
        core = re.sub(r"\s+(District|district|район)\s*$", "", value)
        suffix = " район" if is_cyrillic(value) else " District"
        return gen.adjective(core.strip(), is_cyrillic(value)) + suffix
    if tag in ("cim:StreetDetail.buildingName", "cim:StreetDetail.number",
               "cim:StreetDetail.suiteNumber"):
        return re.sub(r"\d+", lambda m: gen.number(m.group(0)), value)
    if tag == "cim:StreetDetail.addressGeneral":
        return anonymize_text(value, gen)
    return replace_tokens(value, gen)


# Теги, текст которых нужно обрабатывать
TEXT_TAGS = {
    "cim:IdentifiedObject.name", "cim:Name.name", "cim:IdentifiedObject.description",
    "cim:IdentifiedObject.mRID", "me:IdentifiedObject.mRIDStr",
    "cim:Asset.serialNumber", "rh:PowerSystemResource.ccsCode",
    "me:BlobStorage.name", "me:FolderNode.folderName",
    "me:DjRecordTemplate.text", "me:DocumentType.aliasName",
    "me:Location.fiasId", "me:Location.fiasStreetId",
    "cim:Person.lastName", "cim:Person.firstName", "cim:Person.middleName",
    "cim:StreetDetail.name", "cim:StreetDetail.number",
    "cim:StreetDetail.addressGeneral", "cim:StreetDetail.buildingName",
    "cim:StreetDetail.suiteNumber",
    "cim:TownDetail.name", "cim:TownDetail.country", "cim:TownDetail.stateOrProvince",
    "me:Expression.formula", "me:Equipment.nameplate",
    "rf:SensorWinding.accuracyClass", "cim:CurrentTransformer.accuracyClass",
    "cim:CurrentTransformer.ctClass", "me:PSRType.prefix",
    "cim:NameType.description", "me:NameType.aliasName",
}
# Теги, где заменяются только имена (числа и формулы сохраняются)
TOKEN_TAGS = {
    "me:Expression.formula", "me:Equipment.nameplate",
    "rf:SensorWinding.accuracyClass", "cim:CurrentTransformer.accuracyClass",
    "cim:CurrentTransformer.ctClass", "me:PSRType.prefix",
    "cim:NameType.description", "me:NameType.aliasName",
}
ATTACH_TAGS = {"me:MonitelDiagram.image", "me:ACLineSegment.sections",
               "me:BlobStorage.image", "me:MarkerType.diagramView"}
PERSON_CLASSES = {"cim:Customer", "cim:Person", "me:Person"}


def anonymize_value(tag, value, cls, gen):
    """Главная функция: для элемента (тег, значение, класс объекта) -> новое значение.

    Пробелы в начале и в конце значения сохраняем как были: в модели встречаются
    названия, различающиеся только ими.
    """
    core = value.strip()
    if not core:
        return value
    lead = value[:len(value) - len(value.lstrip())]
    trail = value[len(value.rstrip()):]
    return lead + anonymize_core(tag, core, cls, gen) + trail


def anonymize_core(tag, v, cls, gen):
    """Замена значения без учёта обрамляющих пробелов."""

    if tag == "cim:IdentifiedObject.name":
        if LEGAL_RE.match(v):
            return anonymize_legal(v, gen)
        if cls in PERSON_CLASSES:
            return anonymize_fio(v, gen)
        # сначала числа, потом слова: чтобы не переименовывать цифры
        # в уже сгенерированных названиях (Морковная-2)
        return anonymize_text(v, gen)

    if tag in ("cim:Person.lastName", "cim:Person.firstName", "cim:Person.middleName"):
        fio = gen.person(v).split()
        index = {"cim:Person.lastName": 0, "cim:Person.firstName": 1,
                 "cim:Person.middleName": 2}[tag]
        return fio[index] if len(fio) > index else fio[-1]

    if tag in ("cim:StreetDetail.name", "cim:TownDetail.name",
               "cim:TownDetail.country", "cim:TownDetail.stateOrProvince",
               "cim:StreetDetail.addressGeneral", "cim:StreetDetail.buildingName",
               "cim:StreetDetail.number", "cim:StreetDetail.suiteNumber"):
        return anonymize_address(tag, v, gen)

    if tag == "rh:PowerSystemResource.ccsCode":
        # PS110-000677-14-01-360-71 -> PS110-<новые числа>: класс напряжения сохраняем
        head, sep, tail = v.partition("-")
        return head + sep + replace_numbers(tail, gen, protect=False) if sep else v

    if tag in ("cim:Asset.serialNumber", "me:Location.fiasId", "me:Location.fiasStreetId",
               "me:IdentifiedObject.mRIDStr", "cim:IdentifiedObject.mRID"):
        return replace_tokens(replace_numbers(v, gen), gen)

    if tag in TOKEN_TAGS:
        return replace_tokens(v, gen)

    if tag in ("cim:IdentifiedObject.description", "me:DjRecordTemplate.text",
               "me:DocumentType.aliasName"):
        return anonymize_text(v, gen)

    # остальные текстовые элементы (имена, папки, файлы) - обычная замена слов
    return anonymize_text(v, gen)


# ---------------------------------------------------------------------------
# 5. ОБРАБОТКА ВЛОЖЕНИЙ (base64 zip / xml)
# ---------------------------------------------------------------------------

# В диаграммах заменяем только подписи объектов, а не служебные поля
# (имена терминалов, ссылки, переменные выражений, стили и т.п.).
DIAGRAM_TEXT_ATTRS = {
    ("Node", "ElementName"), ("Node", "Text"), ("Node", "text"), ("Node", "Value"),
    ("NavigationLink", "name"), ("Diagram", "Description"),
    ("Parameter1", "ElementName"),
}
ATTACH_TAG_RE = re.compile(r'<([A-Za-z_][\w:.-]*)(\s[^<>]*?)?(/?)>', re.S)
ATTACH_ATTR_RE = re.compile(r'([A-Za-z_][\w:.-]*)="([^"]*)"')


def clean_text_inside(text, gen):
    """Заменяем слова в подписях XML-файла внутри base64-вложения.

    Для сечений обрабатывается атрибут Name, для диаграмм - только
    человекочитаемые подписи объектов (DIAGRAM_TEXT_ATTRS). Служебные поля
    OOXML, имена терминалов, ссылки и стили остаются без изменений.
    """
    stripped = text.lstrip("\ufeff \t\r\n")
    root = re.search(r"<([A-Za-z_][\w:.-]*)", stripped)
    root = root.group(1) if root else ""
    if root == "Sections":
        def allowed(tag, attr):
            return tag == "Section" and attr == "Name"
    elif root == "Diagram":
        def allowed(tag, attr):
            return (tag, attr) in DIAGRAM_TEXT_ATTRS
    else:
        return text

    def fix_attr(m):
        name, value = m.group(1), m.group(2)
        if not allowed(current_tag, name):
            return m.group(0)
        return '%s="%s"' % (name, anonymize_text(value, gen))

    def fix_tag(m):
        nonlocal current_tag
        current_tag = m.group(1)
        attrs = m.group(2) or ""
        tail = m.group(3) or ""
        return "<%s%s%s>" % (current_tag, ATTACH_ATTR_RE.sub(fix_attr, attrs), tail)

    current_tag = ""
    return ATTACH_TAG_RE.sub(fix_tag, text)


def attachment_xml(value):
    """Список XML-строк из base64-вложения (zip-пакет или одиночный XML)."""
    try:
        raw = base64.b64decode(value)
    except Exception:
        return []
    if raw[:2] == b"PK":
        try:
            with zipfile.ZipFile(io.BytesIO(raw)) as src:
                return [src.read(name).decode("utf-8", "replace")
                        for name in src.namelist()
                        if name.lower().endswith((".xml", ".rels", ".txt"))]
        except Exception:
            return []
    if raw.lstrip(b"\xef\xbb\xbf \t\r\n")[:5] == b"<?xml":
        return [raw.decode("utf-8", "replace")]
    return []


def anonymize_attachment(value, gen):
    """Вложение (диаграмма/сечения) -> то же вложение с вычищенными подписями."""
    try:
        raw = base64.b64decode(value)
    except Exception:
        return value
    try:
        if raw[:2] == b"PK":                      # zip-пакет
            src = zipfile.ZipFile(io.BytesIO(raw))
            buf = io.BytesIO()
            with zipfile.ZipFile(buf, "w", zipfile.ZIP_DEFLATED) as dst:
                for item in src.infolist():
                    data = src.read(item.filename)
                    if item.filename.lower().endswith((".xml", ".rels", ".txt")):
                        data = clean_text_inside(
                            data.decode("utf-8", "replace"), gen).encode("utf-8")
                    dst.writestr(item, data)
            return base64.b64encode(buf.getvalue()).decode("ascii")
        bom = b"\xef\xbb\xbf" if raw.startswith(b"\xef\xbb\xbf") else b""
        body = raw[len(bom):]
        if body.lstrip()[:5] == b"<?xml":         # просто XML (в том числе с BOM)
            text = clean_text_inside(body.decode("utf-8", "replace"), gen)
            return base64.b64encode(bom + text.encode("utf-8")).decode("ascii")
    except Exception:
        return value
    return value


# ---------------------------------------------------------------------------
# 6. ЧТЕНИЕ И ЗАПИСЬ ФАЙЛА
# ---------------------------------------------------------------------------

OBJ_START = re.compile(r'^  <([A-Za-z][\w]*(?::[A-Za-z][\w.\-]*)?)\s+rdf:about=')
TEXT_ELEM = re.compile(
    r"<([A-Za-z][\w]*(?::[A-Za-z][\w.\-]*)?)(\s[^<>]*)?>([^<]*)</\1>", re.S)


def scan_names(src_path):
    """Первый проход по файлу: собираем словарь имён собственных.

    В модели есть технические слова (Sub, voltage, защита), которые
    встречаются и с большой, и с маленькой буквы. Названия объектов,
    фамилии и адреса обычно пишутся с большой буквы. Поэтому имя
    собственное - слово, которое с большой буквы встречается чаще, чем
    с маленькой (длина не менее 3, не техническое обозначение).

    Возвращаем множество таких слов в нижнем регистре.
    """
    # Имена собственные в наименованиях пишутся с большой буквы, а технические
    # слова - в основном с маленькой. Но встречаются опечатки и в тексте
    # описаний, поэтому имя - то слово, которое с большой буквы встречается
    # чаще, чем с маленькой.
    capital_words = collections.Counter()
    lower_words = collections.Counter()
    countries = set()        # значения TownDetail.country
    streets = set()          # значения StreetDetail.name
    attr_tag_re = re.compile(r'<([A-Za-z_][\w:.-]*)\b([^<>]*?)/?>', re.S)
    attr_re = re.compile(r'([A-Za-z_][\w:.-]*)="([^"]*)"')
    section_name_re = re.compile(r'\bName="([^"]*)"')

    # Имена собственные в наименованиях бывают составными через «_»
    # (Яблочная_электрические_сети), поэтому слово режем по буквам.
    red_word = re.compile(r"[^\W\d_]+", re.UNICODE)

    def add_words(text):
        for word in red_word.findall(ENTITY_RE.sub(" ", text)):
            low = word.lower()
            if word[:1].isupper():
                capital_words[low] += 1
            else:
                lower_words[low] += 1

    def attachment_words(tag, chunk):
        """Только поля с названиями объектов, без служебных подписей UI."""
        if tag == "me:ACLineSegment.sections":
            return section_name_re.findall(chunk)
        if tag != "me:MonitelDiagram.image":
            return []
        values = []
        for tm in attr_tag_re.finditer(chunk):
            xtag = tm.group(1)
            for am in attr_re.finditer(tm.group(2)):
                xattr, xval = am.group(1), am.group(2)
                if xattr in ("ElementName", "Text", "name", "text"):
                    values.append(xval)
                elif ((xtag == "Node" and xattr == "Value") or
                      (xtag == "Diagram" and xattr == "Description")):
                    values.append(xval)
        return values

    with open(src_path, "rb") as src:
        for raw in src:
            if b"<" not in raw:
                continue
            for match in TEXT_ELEM.finditer(raw.decode("utf-8", "replace")):
                tag, value = match.group(1), match.group(3).strip()
                if tag in ATTACH_TAGS:
                    # двоичные данные base64 не считаем словами: читаем
                    # только подписи в XML внутри вложения
                    for chunk in attachment_xml(match.group(3)):
                        for text in attachment_words(tag, chunk):
                            add_words(text)
                    continue
                if tag not in TEXT_TAGS:
                    # в остальных тегах лежат числа, GUID, base64 и т.п.
                    continue
                if tag == "cim:TownDetail.country" and value:
                    countries.add(value)
                elif tag == "cim:StreetDetail.name" and value:
                    streets.add(value)
                add_words(match.group(3))

    names = {w for w in capital_words if capital_words[w] > lower_words[w]}
    names |= {w for w in FORCE_NAME_WORDS if capital_words[w]}
    # слишком короткие слова («Я», «A») и технические обозначения не в счёт
    names = {w for w in names if len(w) >= 3 and not is_keep(w)}
    return names, countries, streets


def main():
    if len(sys.argv) < 3:
        print("Использование: python anonymize.py input.xml output.xml [mapping.json]")
        return 1
    src_path = sys.argv[1]
    dst_path = sys.argv[2]
    map_path = sys.argv[3] if len(sys.argv) > 3 else "mapping.json"

    print("Первый проход (собираю словарь имён)...")
    vocab, countries, streets = scan_names(src_path)
    print("Найдено собственных имён:", len(vocab),
          "| стран:", len(countries), "| улиц:", len(streets))

    gen = Generator(vocab)
    # адреса обезличиваем заранее, чтобы названия объектов получили те же
    # синтетические страны и улицы, что и поля адреса
    for value in sorted(countries):
        gen.country(value)
    for value in sorted(streets):
        if len(re.sub(r"[^A-Za-zА-Яа-яЁё]", "", street_core(value))) >= 3:
            gen.street(value)
    current_class = None
    changed = 0
    total = 0
    objects = 0

    print("Второй проход (обезличиваю):", src_path)
    with open(src_path, "rb") as src, open(dst_path, "wb") as dst:
        for raw in src:
            line = raw.decode("utf-8", "replace")

            # определяем класс текущего объекта модели
            m = OBJ_START.match(line)
            if m:
                current_class = m.group(1)
                objects += 1
                dst.write(raw)
                continue
            if line.startswith("  </"):
                current_class = None
                dst.write(raw)
                continue


            if "</" not in line or current_class is None:
                dst.write(raw)
                continue

            # переписываем текстовые элементы строки
            def replace_element(match):
                nonlocal changed, total
                tag = match.group(1)
                attrs = match.group(2) or ""
                value = match.group(3)
                total += 1
                if tag in ATTACH_TAGS:
                    new_value = anonymize_attachment(value, gen)
                elif tag in TEXT_TAGS:
                    new_value = anonymize_value(tag, value, current_class, gen)
                else:
                    return match.group(0)
                if new_value != value:
                    changed += 1
                return "<%s%s>%s</%s>" % (tag, attrs, new_value, tag)

            new_line = TEXT_ELEM.sub(replace_element, line)
            dst.write(new_line.encode("utf-8"))

    print("Объектов модели:", objects)
    print("Текстовых элементов просмотрено:", total)
    print("Изменено:", changed)

    data = {
        "seed": SEED,
        "persons": gen.persons,
        "names": gen.tokens,
        "numbers": gen.numbers,
        "streets": gen.streets,
        "countries": gen.countries,
    }
    with open(map_path, "w", encoding="utf-8") as f:
        json.dump(data, f, ensure_ascii=False, indent=1)
    print("Словарь замен сохранён:", map_path)
    print("Готово:", dst_path)
    return 0


if __name__ == "__main__":
    sys.exit(main())
