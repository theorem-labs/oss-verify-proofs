(*                      (               helper, owner          ;                   ): D17b/DUAU/Tr2/D6A/RoBytes6a.v is
   the AU twin of the PLACED DUA r2 text                              md5                                  (            ),
   ported BY MEANING: its data is the AU image's bytes. relabel_au r12 (                 , TOOLS         ) did the paths
   and AddrA -> AddrAU; by hand, the image module Tgt_checksum_fuzzer_dsl_asan -> Tgt_checksum_fuzzer_dsl_asan_ubsan
   (seg0 / seg1 = its segments 000 / 001, the ones AImg.a_find_segment_1 maps [AddrAU.seg0_lo, AddrAU.seg0_hi) and
   [AddrAU.seg1_lo, AddrAU.seg1_hi) to). The AU r-- and r-x segments have the same byte counts as the ASan ones
   (AddrAU.seg0_hi - AddrAU.seg0_lo, AddrAU.seg1_hi - AddrAU.seg1_lo), so the size literals keep their values:        /
          bytes, hex lengths        /        , 624 / 2432 digit blocks, 312 / 1216 byte blocks. Each is checked again by
   vm_compute against the AU segment (seg0_bytes / seg1_bytes, chunk0_len / chunk1_len, chunk0_hex, chunk1_hex_p0..p7,
   lt_chunk0 / lt_chunk1). r12 REVIEW
   lines: 16 REVIEW-DEC, all of them these size literals (values, kept).             's 13-primitive fixes (no of_Z_small,
   no PrimString.make, RB6Dflt.empty) and speed cuts (chunk1_hex_p0..p7) are kept. Statements: as the DUA text, with
   AddrA -> AddrAU and the AU image module. The DUA text's own header follows. *)
(* r2 port (            ,               phase 3 VSN,           ): from 11-15         D17b/D6A/RoBytes6a.v by meaning.
   The image module and its segment names are the same in r2. Address bounds are AddrA's segment notations
   (AddrAU.seg0_lo / seg0_hi / seg1_lo / seg1_hi, the literals AImg.a_find_segment_1 unfolds to); segment bases are
   Z.to_N of them. seg0 (r--) has the same size in r2; seg1 (r-x) ends at r2's AddrAU.seg1_hi, so its byte count, hex
   length and 512-digit block count are r2's (each checked by vm_compute against the r2 segment).
   Proof changes for r2's allowed assumptions and speed (no statement of an 11-15 lemma changed): the chunk defaults are an
   empty string literal (not PrimString.make); the helper of_Z_small is dropped (it needs the Uint63Axioms specification
   axioms) and hex_byte_at's index bound is checked by computation (ltall); the digit check's walkers are top-level and
   the r-x segment's check is cut into 8 pieces. *)
(* zlib 1.4 layout (                 ): made from the 1.3.1 text by                    *)
(* mmap-port ((d), printf on ASan): every byte of the ASan image's read-only segments [AddrAU.seg0_lo, AddrAU.seg1_hi) is
   a read-only image byte (Lib/Mem.ro_byte), so any range there is bytes_at under mem_inv. Each segment is one hex chunk;
   a blockwise check (computed once) shows every hex digit valid. Used for the word musl's strnlen reads past a %s
   argument's NUL. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Uint63.
From Stdlib Require PrimString.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import PropExec MState Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AImg.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_RoBytes6a () := KReplay.lz_vm "##RoC<9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees4D17b4DUAU3Tr23D6A9RoBytes6a:houter_chk!t-x6chunk0K47Corelib4Init9Datatypes3nat02!sEA1!sE25Logic2eq01I!s_;4bool0!tF=!sF%!sf3!t$,0!v+y!w4%!td,7Numbers7BinNums1Z!tb/!sD60!u$83and00C56Stdlib6ZArith6BinInt1Z2le!sB>t!t]@2!sD=8positive!sKI1!sKG3!{Lychk_all_ok!t-{unk0_hex!w/<6to_nat!sF<3div!sc=moduloC!xk2Peano2l!s{-N!s^+Nat1N3ltbC4ELinuxProcessSemantics?!s<2>Riscv!sE+:hex_nybble!tE,7Strings:Prim!s2%3getC6!xH36Cyclic5Int63<Uint63Axioms4of_Z!u|=add!sC=mul!vA=of_na!{3?N02C!|L78eq_ind_r!t&<7div_mod!se83no!xD==mod_pos_bound!sMAneg!sM25omega8PreOmega1Z;div_0_r_ext!sL>mod!sL'!#5x;:comparison!#3A=7!sL%eC4!sG&9micr!t?$;ZifyClasses7rew_iff!x%>ax!sjB:impl_morph!sPB5mkrel!uP<3nat!uI54Znat5Nat2Z6inj_lt!t4Eapp!sK68ZifyInst@!z1%_!~8%_eq!yu9iff_ref!zy=8max_spec!#:,8or!#:g>list02I!tu5:ZM!uM,!t?$Proof00K!sRM2!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol!#8u>1Z03!t6K2!u\N1!v|B!#?M=!sF$!vp76VarMap1t!u%8!sD,!x$7!sD,!t$75Tauto8GFormula08I!v1C7!sQ'0C!su;5eKind!u^=uni!t\?4kind01!t|F7!sJF4K!uHL1!ye>5PExpr!sI8!st13Op2!xs?!us$!sF=6option!z18!tZ2!sIF3!sIE5!x5<8B!v7&!sH6!{d-CZ!sT$Checker_sound!sXA=!sX0C!zr<4f!y]5!#4u$5False!#7>:Z2Nat2id!y4F5!x>I3!sqF3!#3'M3!tEI!tlE!#4O%!sOL7!#F1w5ltall!#OZ}1!#H8}1_hex".
Open Scope Z_scope.

(* r2 port: the chunk definitions' unused default is an empty string literal, not PrimString.make (a kernel primitive
   outside the allowed thirteen). PrimString is imported only inside this module, so its names do not shadow List's. *)
Module RB6Dflt.
  Import PrimString.
  Definition empty : PrimString.string := ""%pstring.
End RB6Dflt.

Definition seg0 : Segment := Tgt_checksum_fuzzer_dsl_asan_ubsan.Tgt_checksum_fuzzer_dsl_asan_ubsan_segment_000.
Definition chunk0 : PrimString.string := match seg_bytes seg0 with [c] => c | _ => RB6Dflt.empty end.

Lemma seg0_bytes : seg_bytes seg0 = [chunk0].
Proof. vm_compute. reflexivity. Qed.
Lemma chunk0_len : PrimString.length chunk0 = 319488%uint63.
Proof. vm_compute. reflexivity. Qed.
Lemma seg0_readable : seg_readable seg0 = true.
Proof. vm_compute. reflexivity. Qed.
Lemma seg0_base : seg_base seg0 = Z.to_N AddrAU.seg0_lo.
Proof. vm_compute. reflexivity. Qed.
Global Opaque chunk0.

(** blockwise validity of the hex digits *)
Fixpoint chk_block (s : PrimString.string) (base : Z) (n : nat) : bool :=
  match n with
  | O => true
  | S k => (hex_nybble (PrimString.get s (Uint63Axioms.of_Z (base + Z.of_nat k))) <? 16)%N && chk_block s base k
  end.
Fixpoint chk_all (s : PrimString.string) (nb : nat) : bool :=
  match nb with
  | O => true
  | S b => chk_block s (Z.of_nat b * 512) 512 && chk_all s b
  end.

Lemma chk_block_ok : forall s base n, chk_block s base n = true ->
  forall k, (k < n)%nat -> (hex_nybble (PrimString.get s (Uint63Axioms.of_Z (base + Z.of_nat k))) <? 16)%N = true.
Proof.
  intros s base n. induction n as [|n IH]; intros H k Hk; [lia|].
  cbn [chk_block] in H. apply andb_true_iff in H. destruct H as [H1 H2].
  destruct (Nat.eq_dec k n) as [->|NE]; [exact H1|]. apply IH; [exact H2|lia].
Qed.
Lemma chk_all_ok : forall s nb, chk_all s nb = true ->
  forall b k, (b < nb)%nat -> (k < 512)%nat ->
  (hex_nybble (PrimString.get s (Uint63Axioms.of_Z (Z.of_nat b * 512 + Z.of_nat k))) <? 16)%N = true.
Proof.
  intros s nb. induction nb as [|nb IH]; intros H b k Hb Hk; [lia|].
  cbn [chk_all] in H. apply andb_true_iff in H. destruct H as [H1 H2].
  destruct (Nat.eq_dec b nb) as [->|NE]; [exact (chk_block_ok _ _ _ H1 k Hk)|]. apply IH; [exact H2|lia|lia].
Qed.

(* (C)                    the check by a twin that walks a binary-integer index (z, z+1, ..) in place of
   base + Z.of_nat k with k a unary number; the digit test is the laid one; houter_chk carries its answer back to chk_all.
   No primitive-integer fact is cited. r2 port: the 11-15 proofs' LOCAL walkers and their asserts (BLK, OUT, CB, BR) are
   top-level here (hblk, houter, hblk_ok, houter_ok, houter_chk), so the r-x segment's check can be cut into pieces
   (houter_add) whose vm_compute and Qed each stay short. *)
Fixpoint hblk (s : PrimString.string) (n : nat) (z : Z) {struct n} : bool :=
  match n with
  | O => true
  | S k => andb (hex_nybble (PrimString.get s (Uint63Axioms.of_Z z)) <? 16)%N (hblk s k (z + 1))
  end.
Fixpoint houter (s : PrimString.string) (nb : nat) (z : Z) {struct nb} : bool :=
  match nb with O => true | S b => andb (hblk s 512%nat z) (houter s b (z + 512)) end.

Lemma hblk_ok : forall s n z, hblk s n z = true -> forall k, (k < n)%nat ->
  (hex_nybble (PrimString.get s (Uint63Axioms.of_Z (z + Z.of_nat k))) <? 16)%N = true.
Proof.
  intros s n. induction n as [|n IH]; intros z H k Hk; [lia|].
  change (hblk s (S n) z)
    with (andb (hex_nybble (PrimString.get s (Uint63Axioms.of_Z z)) <? 16)%N (hblk s n (z + 1))) in H.
  apply andb_true_iff in H. destruct H as [H1 H2].
  destruct k as [|k].
  - replace (z + Z.of_nat 0) with z by lia. exact H1.
  - replace (z + Z.of_nat (S k)) with (z + 1 + Z.of_nat k) by lia. exact (IH (z + 1) H2 k ltac:(lia)).
Qed.

Lemma houter_ok : forall s nb z, houter s nb z = true -> forall b, (b < nb)%nat -> forall k, (k < 512)%nat ->
  (hex_nybble (PrimString.get s (Uint63Axioms.of_Z (z + (Z.of_nat b * 512 + Z.of_nat k)))) <? 16)%N = true.
Proof.
  intros s nb. induction nb as [|nb IH]; intros z H b Hb k Hk; [lia|].
  change (houter s (S nb) z) with (andb (hblk s 512%nat z) (houter s nb (z + 512))) in H.
  apply andb_true_iff in H. destruct H as [H1 H2].
  destruct b as [|b].
  - replace (z + (Z.of_nat 0 * 512 + Z.of_nat k)) with (z + Z.of_nat k) by lia. exact (hblk_ok s 512%nat z H1 k Hk).
  - replace (z + (Z.of_nat (S b) * 512 + Z.of_nat k)) with (z + 512 + (Z.of_nat b * 512 + Z.of_nat k)) by lia.
    exact (IH (z + 512) H2 b ltac:(lia) k Hk).
Qed.

Lemma houter_chk : forall s nb, houter s nb 0 = true -> chk_all s nb = true.
Proof.
  assert (CB : forall s base n,
            (forall k, (k < n)%nat -> (hex_nybble (PrimString.get s (Uint63Axioms.of_Z (base + Z.of_nat k))) <? 16)%N = true) ->
            chk_block s base n = true).
  { intros s base n. induction n as [|n IH]; intros H; [reflexivity|].
    cbn [chk_block]. apply andb_true_iff. split; [apply H; lia | apply IH; intros k Hk; apply H; lia]. }
  intros s nb HO.
  assert (P : forall b k, (b < nb)%nat -> (k < 512)%nat ->
            (hex_nybble (PrimString.get s (Uint63Axioms.of_Z (Z.of_nat b * 512 + Z.of_nat k))) <? 16)%N = true).
  { intros b k Hb Hk. exact (houter_ok s nb 0 HO b Hb k Hk). }
  clear HO. induction nb as [|nb IH]; [reflexivity|].
  cbn [chk_all]. apply andb_true_iff. split.
  - apply CB. intros k Hk. apply P; lia.
  - apply IH. intros b k Hb Hk. apply P; lia.
Qed.

Lemma houter_add : forall s a b z z', z' = z + Z.of_nat a * 512 ->
  houter s a z = true -> houter s b z' = true -> houter s (a + b) z = true.
Proof.
  intros s a. induction a as [|a IH]; intros b z z' EZ HA HB.
  - change (0 + b)%nat with b. replace z with z' by lia. exact HB.
  - change (S a + b)%nat with (S (a + b)).
    change (houter s (S a) z) with (andb (hblk s 512%nat z) (houter s a (z + 512))) in HA.
    apply andb_true_iff in HA. destruct HA as [H1 H2].
    change (houter s (S (a + b)) z) with (andb (hblk s 512%nat z) (houter s (a + b) (z + 512))).
    apply andb_true_iff. split; [exact H1|]. exact (IH b (z + 512) z' ltac:(lia) H2 HB).
Qed.

Lemma chunk0_hex : chk_all chunk0 624 = true.
Proof. ltac2:(KReplay.run1z (kr_t_RoBytes6a ()) [] "##KNp%1g0000g001PS10g002lS11Q!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%Sg003KO1!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$bS12g003jg004DS13g004dS14O2g005DQ!s8$5^Q10Q!sP$7:O3Q14O3dO3o").
Qed.

Lemma chunk0_nyb : forall j, 0 <= j < 319488 ->
  (hex_nybble (PrimString.get chunk0 (Uint63Axioms.of_Z j)) <? 16)%N = true.
Proof.
  ltac2:(KReplay.run1z (kr_t_RoBytes6a ()) [] "#$Blp%1p%2p%3p'2g007XS10g0086S11g008QS1!s>$:S13f0O2S14g008mS15f0g009IS16g009gS17Q!s%Fg00:LS18Q!s%&!s:&;1S19O1O1S1:O1!s$/S1;!s71!s='<O2O2g00;Vg001PS1=g002lS1>Q!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%Sg003KS1?!#<c$@O1S1A!#=#6!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s${S1B!sKE!s$~!s$~!s$'S1Cg00=6g00>VS1Dg00?6S1Ef1Q16!#LE9:!s_%F!sn1GO2O1S1HQ!sk%SS1If1Q!s=%O5g00@3S1JQ1HQ1CO2Q1JQ1DQ1If2!sJ$S1KO1S1LQ1BO2g005DS1Mg004DS1Ng00@KS1Og00@hS1Pg00AjS1QQ1=g00BKS1Rg00C<S1Sg00CYS1Tg00D6S1U!t3$Ef3!t3&VO1S1WO!tf%Q!sE&I!sE+X!uA%YO2S1ZO1O2O1g00DVQ1FO1S1[!ti$4dS1\O3pB1000!s+%g00E4S1]Q10Q1E!uI+^!s6$MQ10f3Q1SQ1Tf0!tH&YO2O3i201zpB0120Q!sc&K!sY4Q1V!sZ$f0O2O3!sT%g00ERS1_!t8+`g00F3!s_%Q1GQ13O3S1aO1S1b!su3GQ1VO2Q1X!sv%1000S1cg00FLS1d!v&+eQ15Q1!s4'fQ11Q12!s7$If4!s<&gO2!sL$g!xV%2!st'hg00G3S1i!sP+j!sN$!tg$2S1k!st$!s7%If5!sJ&lO2!t1$l!sL$!st,mg00GZS1n!sP+oQ1a!uc'Ef6!s<&p!um$!s\'qg00H@S1r!sF+s!s\-If7!s<&tf7!s[,uQ1E!s@+v!sP&8!s6&wQ10f5g003jS1xg00Hfg00IL!vD'O2Q1feO1S1y!uV$4Q15!x_&S1zO2S1{g00ImS1|!{e%f2O1!{t$S1}!s8/BO2S1~!ty$NQ1OQ1PQ!{S$Q1R!x3'UQ1Df4O1!{10f3!z~$20!}&$!sq$[O2Q1\O3S21!zo/Q15g00JTS22Q13f2O2S23!~P$;O1S24O2S25Q15Q2!xo&26Q!sh1S27g00K1S28Q!u4+1!u4'29!u4?20!u'/2!u'%:!u'5!tz+Q10Q!tx%0O2i211x!{n$1S2;f2O1S2<Q!u&%=p-0p-0f1f!t{&i221y!sS$2!sY'>!uN$;f!tD$?!uU&@!t~@:!t~/!#5H$!w$6A!~}$K[S2Bg00L@S2C!yX$J!s_$5g00L_S2D!xU'2<g00MAS2E!uU$!sR%0Q1DQ10f0!t|%Q1UQ2;g00MfS2Ff2f2Q1xQ10f2O2O<Q1CQ24!s8%!uw$O<S2GQ28Q29Q2AQ2@!s+$BQ!tW1Q!tR%1O1Q2?Q!tMEQ2Ff1f1!tH&1!tH%B!}s$!tH$!{b$<S2Hg00NSS2IQ2AO1O6O6f8O4S2JQ!yB$O1S2K!z++Lg00OSS2M!~i'!s>$!}U&23f2O3O2!#3{$f2!~o$!sB+!~E$O!sl$N!y,&3O2S2O!sE$!t1$5O2S2PQ!t+/5!sh,2!sI+Qf5!t6-5!t60Q!t6-R!s[&6O2S2S!vI'0Q10g00OmS2Tg00PMS2Ug00Q9S2Vg00QeS2W!sI%RNS2X!s1%S7!s-&XQ19O1O2S2Yg00T6S2Z!sy$>Q1?!s>%[O3Q!s;&?O2S2\O3g00T_S2]!z%$UKS2^Q2UO1!s?$UkS2_!s5$g00VK!t5%ViS2`!yH&f1Q!s2%3O2O4S2ag00WGS2bQ10!s[$WeS2cg00XIS2d!s;'Y4S2eg00YSS2fQ2fg00Z3S2gQ2cQ!sL&Q2eQ!sB$Q2gg00ZS!s?:[7S2h!sB;[S2i!u&%\FS2j!yp'S2kg00\iS2lQ!s<&!x\$mO4g00]PS2nO7O6S2og00^0S2pQ2fO1Q!t79Q!t2'^RS2q!st$9O2S2rQ2lg00_5S2s!sG%_XS2t!xw$kQ!sP&7!wx+uO3!s;'8!s;+vO3O4Q!t]$8Q!tUGQ!tE$Q!t@$Q!t;&uQ2kO3Q!ss0g00`;!sm,gO2S2wg00`]f0!~p&NQ1\!zy&Ng00aOf!x`$Q1\O3dg00b;!vX%f1O3O4S2xi234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1!~v$6i274__x!#6Q$7i284__x!#@&$8!|'-ag00bZ!#8~&y!#?o%1!#?o'!~h%z!zM$!#8;'!sJ/!#@n%!sG/pB1126!s+$7!s+$8f0f7f8f@f=O4i297__arith!u-$9i2:2z6!s2$:i2;2H!s2%;i2<2z5!s2$<i2=2H!s2%=!s+%i2>2H1!s2$>i2?1r!s1$?i2@1q!s1$@i2A2H4!s2$Ai2B2H3!s2$Bi2C2H2!s2$C!sf'D2H0!s2$DQ1UQ1LO1S2{g00c7S2|Q1KQ1`Q1cQ1eQ1hQ1jQ1mQ1oQ1qQ1sQ1uQ!#?n%w!s+$yQ1{p-!v}$!~Y&Q!~R&!~9&!zH$}Q!~2&!}Z=cUS2~!zY9!zp@mg00d9S30Q2r!z_&S31g00d`S32!s`7f3O6S33O7!{z+31O8Q2wQ2x!v5$!vY%!vk%5!yw'E4__p!z,%E!ug&11Q14f1!#DT%3f1!#DQ&!y&-Ef0Q15!#G>&34f2f1O!t/%9!wV%S3!xY%?!x7%!x1%!x'%!w}/!ww%O2O6!#JE&^O1O1S36Q2|Q1^!w{SQ2JQ27Q2LQ2NQ!#:I%PQ2RQ2SQ10!#@E$!|I,2TQ2Ug00eDQ2W!s7$!#8U$AO2S37!s:1@O2S38Q2[O3O3Q2V!sD'\!s9$Q2]O2O2!yD'O3!yF,a!y<BQ!y7:!xU:5O6S39!yUBvg00f0S3:Q2k!#56&!y/,!tV;!s=:o!#6dIu!#6d3kQ2r!#6d2S3;!tWD!|@XQ30Q2u!t6&!v\;6O6S3<!|32O8!|7C!#7$$!#6x$!|;%i2F4__p!#7B$FS3=!yr311f3Q34O2Q!#79'3Q1SQ2zf4!#Oy,3>!#OY'f3O2S3?f6O2Q3?!#I|-!#7::!}B%!s+$FS3@!}K%@Q1<!}s+7O2S3Af7f@f8f6f=f?O8!}]-:!s+$;!s+$<!s+$=!s+-!}T%!}xN!u\$2!#9o%3!#Ow$Q2{O2O3!#T$&!|[%!#W<$E!#Qn%!#N]%!s='lO1S3BQ1B!#<X&!#JM1f!#L09!s+'0120f1f3f0O6!sz$W!t,0g!#MT%!t&95!t&?f0Q2CQ2C!wy$Jf1f0O!#TH$U!#P`$Uf1O1O2S3C!#Mj,!s;$Q1Uf0O1!tT$f2!#6R+S3DQ3CQ1Jf3f!#T:'Q2D!t&%f0n20010!s#$12!s-%0i2G1m!u]$Gi2H1n!s1$HS3E!tk&3D!y$$G!s+$HS3Ff!#K6$E!#U/&3GO1S3HQ1C!w\&3G!w\$5f0Q1UQ1CO!tn$!#Y#$_!s\+IQ!#X4'6!#X4,pO2Q1I!#UU%!{@/JQ1d!#Ul&3KQ!#X'/t!vW&t!s\&!sZ'LQ1i!#Up&3MQ!#Wi/w!{<&w!#W_03NQ1n!#V<&3O!#WZ/9!#P`%!#WW+3PQ1r!s>&S3Q!#WR/!#Q6$f:!sS,RQ1E!s=&S3!#KW$If;!s6&TQ!#9l'1|Q1}Q!#VK9f?!#Q{33U!ym/Q25Q26Q!s;1S3VQ!#UK$!#U<9f>!#Tw92=Q2>Q!#Sr9f=!t[5WO2Q!#R/'3WQ2@!s+$HQ2IQ3W!#Pr%9O4S3XQ3V!#<KO!#;o+!#<>+X!s+$YQ38O3!s:'[g00f!#O+%g@!sh$GO2Q2\O3!s$%Q2]!#<Mp!#9DFv!#9D'9!#<,D!#:v[3<!#<GC3:!#NS&<O2!#=g5!#LlA!se+24!se,!#;=W!#;5$!#;24!#9e%2O2S3Yf3O2Q3>Q11f6Q15f3!u,%2!s2%24!#E#,!#:{If0!t/&C!sl%!#3$$f7fC!#:u%B!#:uxQ1UQ3HO1Q2|Q3GQ3IQ3JQ3KQ3LQ3MQ3NQ3OQ3PQ3QQ3RQ!#3#$!~u/!|>@Q3=Q!#=J&C!#=J$3A!uI~!uI&O2O6!#Hy%DQ3EQ3Ff0Q3BQ1B!#=9&lQ!#8[-B!#8[,!uvR!#MX:}!#G8Z3!{PH!#Fp&S3Z!#Co-Z!{TH!#Lt+f1Q1z!z,%!#f|$!zg4Ef0Q3Y!#Lj4!wSM!yv$B!yv%1l!v~N!#MtR!x`'O2i2I1H!s3$I!s9%!s2%i2J2Hj!uy$Ji2K1!s1%Ko").
Qed.

(* r2 port: the 11-15 helper of_Z_small (to_Z (of_Z z) = z below 2^62) is dropped. Its proof cites Uint63.of_Z_spec,
   and with ltb_spec at its users that pulls the Uint63Axioms specification axioms. hex_byte_at's index bound
   (of_Z (2 i + 1) <? the chunk length) is checked instead by computation for every byte index of the chunk, blockwise
   like the digit check (ltblk, ltall, ltall_idx; lt_chunk0 / lt_chunk1). *)
Fixpoint ltblk (bnd : PrimInt63.int) (n : nat) (z : Z) {struct n} : bool :=
  match n with
  | O => true
  | S k => andb (Uint63Axioms.of_Z (2 * z + 1) <? bnd)%uint63 (ltblk bnd k (z + 1))
  end.
Fixpoint ltall (bnd : PrimInt63.int) (nb : nat) (z : Z) {struct nb} : bool :=
  match nb with O => true | S b => andb (ltblk bnd 512%nat z) (ltall bnd b (z + 512)) end.

Lemma ltblk_ok : forall bnd n z, ltblk bnd n z = true -> forall k, (k < n)%nat ->
  (Uint63Axioms.of_Z (2 * (z + Z.of_nat k) + 1) <? bnd)%uint63 = true.
Proof.
  intros bnd n. induction n as [|n IH]; intros z H k Hk; [lia|].
  change (ltblk bnd (S n) z) with (andb (Uint63Axioms.of_Z (2 * z + 1) <? bnd)%uint63 (ltblk bnd n (z + 1))) in H.
  apply andb_true_iff in H. destruct H as [H1 H2].
  destruct k as [|k].
  - replace (z + Z.of_nat 0) with z by lia. exact H1.
  - replace (z + Z.of_nat (S k)) with (z + 1 + Z.of_nat k) by lia. exact (IH (z + 1) H2 k ltac:(lia)).
Qed.

Lemma ltall_ok : forall bnd nb z, ltall bnd nb z = true -> forall b, (b < nb)%nat -> forall k, (k < 512)%nat ->
  (Uint63Axioms.of_Z (2 * (z + (Z.of_nat b * 512 + Z.of_nat k)) + 1) <? bnd)%uint63 = true.
Proof.
  intros bnd nb. induction nb as [|nb IH]; intros z H b Hb k Hk; [lia|].
  change (ltall bnd (S nb) z) with (andb (ltblk bnd 512%nat z) (ltall bnd nb (z + 512))) in H.
  apply andb_true_iff in H. destruct H as [H1 H2].
  destruct b as [|b].
  - replace (z + (Z.of_nat 0 * 512 + Z.of_nat k)) with (z + Z.of_nat k) by lia. exact (ltblk_ok bnd 512%nat z H1 k Hk).
  - replace (z + (Z.of_nat (S b) * 512 + Z.of_nat k)) with (z + 512 + (Z.of_nat b * 512 + Z.of_nat k)) by lia.
    exact (IH (z + 512) H2 b ltac:(lia) k Hk).
Qed.

Lemma ltall_idx : forall bnd nb (i : N), ltall bnd nb 0 = true -> Z.of_N i < Z.of_nat nb * 512 ->
  (Uint63Axioms.of_Z (Z.of_N (2 * i + 1)) <? bnd)%uint63 = true.
Proof.
  intros bnd nb i H Hi.
  assert (Hb : (Z.to_nat (Z.of_N i / 512) < nb)%nat)
    by (apply Nat2Z.inj_lt; rewrite Z2Nat.id by (Z.div_mod_to_equations; lia); Z.div_mod_to_equations; lia).
  assert (Hk : (Z.to_nat (Z.of_N i mod 512) < 512)%nat)
    by (apply Nat2Z.inj_lt; rewrite Z2Nat.id by (Z.div_mod_to_equations; lia); Z.div_mod_to_equations; lia).
  pose proof (ltall_ok bnd nb 0 H _ Hb _ Hk) as L.
  replace (Z.of_N (2 * i + 1))
    with (2 * (0 + (Z.of_nat (Z.to_nat (Z.of_N i / 512)) * 512 + Z.of_nat (Z.to_nat (Z.of_N i mod 512)))) + 1)
    by (rewrite !Z2Nat.id by (Z.div_mod_to_equations; lia); Z.div_mod_to_equations; lia).
  exact L.
Qed.

Lemma lt_chunk0 : ltall 319488%uint63 312 0 = true.
Proof. vm_compute. reflexivity. Qed.
Lemma lt_chunk1 : ltall 1245184%uint63 1216 0 = true.
Proof. ltac2:(KReplay.run1z (kr_t_RoBytes6a ()) [] "##l{p%1g003jg004DS10g004dS11O2g005DQ!s8$gip@04`0!s#&g002lS12Q!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%bg003KO1!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$cg007:O3Q11O3do").
Qed.

Lemma hex_byte_at_chunk0 : forall i, (i < 159744)%N -> exists b, hex_byte_at chunk0 i = Some b.
Proof.
  intros i Hi. unfold hex_byte_at. cbv zeta. rewrite !chunk0_len.
  assert (L1 : (Uint63Axioms.of_Z (Z.of_N (2 * i + 1)) <? 319488)%uint63 = true).
  { apply (ltall_idx _ 312 i lt_chunk0). assert (E : Z.of_nat 312 = 312) by reflexivity. lia. }
  rewrite L1. cbn [orb].
  pose proof (chunk0_nyb (Z.of_N (2 * i)) ltac:(lia)) as N1. pose proof (chunk0_nyb (Z.of_N (2 * i + 1)) ltac:(lia)) as N2.
  rewrite N1, N2. cbn [andb]. eexists. reflexivity.
Qed.

(** the read-only data segment's bytes *)
Lemma ro_byte_seg0 : forall x, AddrAU.seg0_lo <= x < AddrAU.seg0_hi -> exists b, ro_byte asegs x b.
Proof.
  intros x Hx. unfold ro_byte.
  assert (WX : bv_unsigned (wa x) = x) by (unfold wa; apply unsigned_lit; lia).
  assert (RA : ro_addr asegs (wa x) = true) by (rewrite a_ro_addr, WX; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
  unfold seg_rom, memory_read. rewrite WX.
  change (Z.of_N 1) with 1. rewrite a_find_segment_1 by lia.
  replace ((AddrAU.seg0_lo <=? x) && (x + 1 <=? AddrAU.seg0_hi))%bool with true by (symmetry; apply andb_true_iff; split; apply Z.leb_le; lia).
  fold seg0. rewrite seg0_readable, seg0_base, seg0_bytes.
  cbn [segment_read_bytes N.to_nat Pos.to_nat Pos.iter_op Nat.add segment_byte_at].
  set (off := Z.to_N (x - Z.of_N (Z.to_N AddrAU.seg0_lo))).
  change (N.to_nat 1) with 1%nat. cbn [segment_read_bytes segment_byte_at].
  rewrite chunk0_len. change (Z.to_N (Uint63Axioms.to_Z 319488%uint63 / 2)) with 159744%N.
  assert (OFF : (off < 159744)%N) by (subst off; lia).
  rewrite (proj2 (N.ltb_lt _ _) OFF).
  destruct (hex_byte_at_chunk0 off OFF) as [b Hb]. rewrite Hb.
  exists b. split; [reflexivity | exact RA].
Qed.

(** the text segment [AddrAU.seg1_lo, AddrAU.seg1_hi), likewise (one hex chunk) *)
Definition seg1 : Segment := Tgt_checksum_fuzzer_dsl_asan_ubsan.Tgt_checksum_fuzzer_dsl_asan_ubsan_segment_001.
Definition chunk1 : PrimString.string := match seg_bytes seg1 with [c] => c | _ => RB6Dflt.empty end.
Lemma seg1_bytes : seg_bytes seg1 = [chunk1].
Proof. vm_compute. reflexivity. Qed.
Lemma chunk1_len : PrimString.length chunk1 = 1245184%uint63.
Proof. vm_compute. reflexivity. Qed.
Lemma seg1_readable : seg_readable seg1 = true.
Proof. vm_compute. reflexivity. Qed.
Lemma seg1_base : seg_base seg1 = Z.to_N AddrAU.seg1_lo.
Proof. vm_compute. reflexivity. Qed.
Global Opaque chunk1.
(* r2 port: the r-x segment's digit check in 8 pieces of 304 blocks (one vm_compute of 2432 blocks took 4.7 s, its
   Qed 4.9 s); houter_add joins them; the statement is unchanged. *)
Lemma chunk1_hex_p0 : houter chunk1 304 (0 * 304 * 512) = true.
Proof. ltac2:(KReplay.run1z (kr_t_RoBytes6a ()) [] "##:Qp%1g003jg004DS10g004dS11O2g005DQ!s8$5^g00iDg002lS12Q!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%|g003KO1!s$~!s$~!s$~!s$~!s$~!s$~!s$_g00CYS13Q13g007:g009IS14g009gS15Q!s%'g00:LS16Q16!s7+;!si$S17!s|22Q14Q!sb-!s%-!sQ31O2O3Q11O3do").
Qed.
Lemma chunk1_hex_p1 : houter chunk1 304 (1 * 304 * 512) = true.
Proof. ltac2:(KReplay.run1z (kr_t_RoBytes6a ()) [] "##:Wp%1g003jg004DS10g004dS11O2g005DQ!s8$5^g00iDg002lS12Q!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%|g003KO1!s$~!s$~!s$~!s$~!s$~!s$~!s$_g00CYS13Q13g009IS14g00;1S15O1Q!s3$9gS16Q!s%'g00:LS17Q17!s:'5O1O1S18!t&22Q14Q!s`-!s%-!sQ31O2O3Q11O3do").
Qed.
Lemma chunk1_hex_p2 : houter chunk1 304 (2 * 304 * 512) = true.
Proof. ltac2:(KReplay.run1z (kr_t_RoBytes6a ()) [] "##:\p%1g003jg004DS10g004dS11O2g005DQ!s8$5^g00iDg002lS12Q!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%|g003KO1!s$~!s$~!s$~!s$~!s$~!s$~!s$_g00CYS13Q13g009IS14g009gS15g00;1S16O1O1Q14Q15!s%+g00:LS17Q17!s:'!sM$S18!t/22!s`2!s%-!sQ31O2O3Q11O3do").
Qed.
Lemma chunk1_hex_p3 : houter chunk1 304 (3 * 304 * 512) = true.
Proof. ltac2:(KReplay.run1z (kr_t_RoBytes6a ()) [] "##:\p%1g003jg004DS10g004dS11O2g005DQ!s8$5^g00iDg002lS12Q!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%|g003KO1!s$~!s$~!s$~!s$~!s$~!s$~!s$_g00CYS13Q13g009IS14g00:LS15g00;1S16O1O1Q!s=$9gS17Q!s%,5!s%$!s2%!sM$S18!t/22Q14Q!s[0!s%+!sQ31O2O3Q11O3do").
Qed.
Lemma chunk1_hex_p4 : houter chunk1 304 (4 * 304 * 512) = true.
Proof. ltac2:(KReplay.run1z (kr_t_RoBytes6a ()) [] "##:Tp%1g003jg004DS10g004dS11O2g005DQ!s8$5^g00iDg002lS12Q!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%|g003KO1!s$~!s$~!s$~!s$~!s$~!s$~!s$_g00CYS13Q13g009IS14g009gS15Q15g00;!sM$S16O1Q14Q!s=$Q!sC':LS17Q17Q16!t#22!sS2!s%-!sQ31O2O3Q11O3do").
Qed.
Lemma chunk1_hex_p5 : houter chunk1 304 (5 * 304 * 512) = true.
Proof. ltac2:(KReplay.run1z (kr_t_RoBytes6a ()) [] "##:ap%1g003jg004DS10g004dS11O2g005DQ!s8$5^g00iDg002lS12Q!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%|g003KO1!s$~!s$~!s$~!s$~!s$~!s$~!s$_g00CYS13Q13g009IS14g00:LS15g009gS16g00;1S17!sW%Q14Q16!s%-5!s%$!s2%!sJ$S18!t422!s[4!s%+!sQ31O2O3Q11O3do").
Qed.
Lemma chunk1_hex_p6 : houter chunk1 304 (6 * 304 * 512) = true.
Proof. ltac2:(KReplay.run1z (kr_t_RoBytes6a ()) [] "##:ap%1g003jg004DS10g004dS11O2g005DQ!s8$5^g00iDg002lS12Q!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%|g003KO1!s$~!s$~!s$~!s$~!s$~!s$~!s$_g00CYS13Q13g009IS14g009gS15g00:LS16g00;1S17!sW%Q14Q15!s%-6!s%$!s2%!sJ$S18!t422!s[4!s%+!sQ31O2O3Q11O3do").
Qed.
Lemma chunk1_hex_p7 : houter chunk1 304 (7 * 304 * 512) = true.
Proof. ltac2:(KReplay.run1z (kr_t_RoBytes6a ()) [] "##:ap%1g003jg004DS10g004dS11O2g005DQ!s8$5^g00iDg002lS12Q!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%|g003KO1!s$~!s$~!s$~!s$~!s$~!s$~!s$_g00CYS13Q13g009IS14g00:LS15Q15g00;1S16!sR%Q!sB$9gS17Q!s%,5!s%$!s2%!sO$S18!t422Q14Q!s[0!s%+!sQ31O2O3Q11O3do").
Qed.
Lemma chunk1_hex : chk_all chunk1 2432 = true.
Proof.
  apply houter_chk.
  apply (houter_add chunk1 304 _ (0 * 304 * 512) (1 * 304 * 512) eq_refl chunk1_hex_p0).
  apply (houter_add chunk1 304 _ (1 * 304 * 512) (2 * 304 * 512) eq_refl chunk1_hex_p1).
  apply (houter_add chunk1 304 _ (2 * 304 * 512) (3 * 304 * 512) eq_refl chunk1_hex_p2).
  apply (houter_add chunk1 304 _ (3 * 304 * 512) (4 * 304 * 512) eq_refl chunk1_hex_p3).
  apply (houter_add chunk1 304 _ (4 * 304 * 512) (5 * 304 * 512) eq_refl chunk1_hex_p4).
  apply (houter_add chunk1 304 _ (5 * 304 * 512) (6 * 304 * 512) eq_refl chunk1_hex_p5).
  apply (houter_add chunk1 304 _ (6 * 304 * 512) (7 * 304 * 512) eq_refl chunk1_hex_p6).
  exact chunk1_hex_p7.
Qed.
Lemma chunk1_nyb : forall j, 0 <= j < 1245184 ->
  (hex_nybble (PrimString.get chunk1 (Uint63Axioms.of_Z j)) <? 16)%N = true.
Proof.
  ltac2:(KReplay.run1z (kr_t_RoBytes6a ()) [] "#%Q^p%1p%2p%3p'2g007XS10g0086S11g008QS1!s>$:S13f0O2S14g008mS15f0g009IS16g009gS17Q!s%Og00:LS18Q18!s7+;1S19O1O1S1:O1!s$3S1;!s;5O1S1<O2O2g00;Vg00iDS1=g002lS1>Q!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%Jg003KS1?!#zC$@O1S1A!#z_6!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s${S1B!sKE!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$NS1Cg00j`g00>VS1Dg00?6S1Ef1Q16!$[-9:!s_%F!sn1GO2O1S1HQ!sk%SS1If1Q!s=%O5g00@3S1JQ1HQ1CO2Q1JQ1DQ1If2!sJ$S1KO1S1LQ1BO2g005DS1Mg004DS1Ng00@KS1Og00@hS1Pg00AjS1QQ1=g00BKS1Rg00C<S1Sg00CYS1Tg00D6S1U!t3$Ef3!t3&VO1S1WO!tf%Q!sE&I!sE+X!uA%YO2S1ZO1O2O1g00DVQ1FO1S1[!ti$4dS1\O3pB1000!s+%g00E4S1]Q10Q1E!uI+^!s6$MQ10f3Q1SQ1Tf0!tH&YO2O3i201zpB0120Q!sc&K!sY4Q1V!sZ$f0O2O3!sT%g00ERS1_!t8+`g00F3!s_%Q1GQ13O3S1aO1S1b!su3GQ1VO2Q1X!sv%1000S1cg00FLS1d!v&+eQ15Q1!s4'fQ11Q12!s7$If4!s<&gO2!sL$g!xV%2!st'hg00G3S1i!sP+j!sN$!tg$2S1k!st$!s7%If5!sJ&lO2!t1$l!sL$!st,mg00GZS1n!sP+oQ1a!uc'Ef6!s<&p!um$!s\'qg00H@S1r!sF+s!s\-If7!s<&tf7!s[,uQ1E!s@+v!sP&8!s6&wQ10f5g003jS1xg00Hfg00IL!vD'O2Q1feO1S1y!uV$4Q15!x_&S1zO2S1{g00ImS1|!{e%f2O1!{t$S1}!s8/BO2S1~!ty$NQ1OQ1PQ!{S$Q1R!x3'UQ1Df4O1!{10f3!z~$20!}&$!sq$[O2Q1\O3S21!zo/Q15g00JTS22Q13f2O2S23!~P$;O1S24O2S25Q15Q2!xo&26Q!sh1S27g00K1S28Q!u4+1!u4'29!u4?20!u'/2!u'%:!u'5!tz+Q10Q!tx%0O2i211x!{n$1S2;f2O1S2<Q!u&%=p-0p-0f1f!t{&i221y!sS$2!sY'>!uN$;f!tD$?!uU&@!t~@:!t~/!#5H$!w$6A!~}$K[S2Bg00L@S2C!yX$J!s_$5g00L_S2D!xU'2<g00MAS2E!uU$!sR%0Q1DQ10f0!t|%Q1UQ2;g00MfS2Ff2f2Q1xQ10f2O2O<Q1CQ24!s8%!uw$O<S2GQ28Q29Q2AQ2@!s+$BQ!tW1Q!tR%1O1Q2?Q!tMEQ2Ff1f1!tH&1!tH%B!}s$!tH$!{b$<S2Hg00NSS2IQ2AO1O6O6f8O4S2JQ!yB$O1S2K!z++Lg00OSS2M!~i'!s>$!}U&23f2O3O2!#3{$f2!~o$!sB+!~E$O!sl$N!y,&3O2S2O!sE$!t1$5O2S2PQ!t+/5!sh,2!sI+Qf5!t6-5!t60Q!t6-R!s[&6O2S2S!vI'0Q10g00OmS2Tg00PMS2Ug00Q9S2Vg00QeS2W!sI%RNS2X!s1%S7!s-&XQ19O1O2S2Yg00T6S2Z!sy$>Q1?!s>%[O3Q!s;&?O2S2\O3g00T_S2]!z%$UKS2^Q2UO1!s?$UkS2_!s5$g00VK!t5%ViS2`!yH&f1Q!s2%3O2O4S2ag00WGS2bQ10!s[$WeS2cg00XIS2d!s;'Y4S2eg00YSS2fQ2fg00Z3S2gQ2cQ!sL&Q2eQ!sB$Q2gg00ZS!s?:[7S2h!sB;[S2i!u&%\FS2j!yp'S2kg00\iS2lQ!s<&!x\$mO4g00]PS2nO7O6S2og00^0S2pQ2fO1Q!t79Q!t2'^RS2q!st$9O2S2rQ2lg00_5S2s!sG%_XS2t!xw$kQ!sP&7!wx+uO3!s;'8!s;+vO3O4Q!t]$8Q!tUGQ!tE$Q!t@$Q!t;&uQ2kO3Q!ss0g00`;!sm,gO2S2wg00`]f0!~p&NQ1\!zy&Ng00aOf!x`$Q1\O3dg00b;!vX%f1O3O4S2xi234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1!~v$6i274__x!#6Q$7i284__x!#@&$8!|'-ag00bZ!#8~&y!#?o%1!#?o'!~h%z!zM$!#8;'!sJ/!#@n%!sG/pB1126!s+$7!s+$8f0f7f8f@f=O4i297__arith!u-$9i2:2z6!s2$:i2;2H!s2%;i2<2z5!s2$<i2=2H!s2%=!s+%i2>2H1!s2$>i2?1r!s1$?i2@1q!s1$@i2A2H4!s2$Ai2B2H3!s2$Bi2C2H2!s2$C!sf'D2H0!s2$DQ1UQ1LO1S2{g00c7S2|Q1KQ1`Q1cQ1eQ1hQ1jQ1mQ1oQ1qQ1sQ1uQ!#?n%w!s+$yQ1{p-!v}$!~Y&Q!~R&!~9&!zH$}Q!~2&!}Z=cUS2~!zY9!zp@mg00d9S30Q2r!z_&S31g00d`S32!s`7f3O6S33O7!{z+31O8Q2wQ2x!v5$!vY%!vk%5!yw'E4__p!z,%E!ug&11Q14f1!#DT%3f1!#DQ&!y&-Ef0Q15!#G>&34f2f1O!t/%9!wV%S3!xY%?!x7%!x1%!x'%!w}/!ww%O2O6!#JE&^O1O1S36Q2|Q1^!w{SQ2JQ27Q2LQ2NQ!#:I%PQ2RQ2SQ10!#@E$!|I,2TQ2Ug00eDQ2W!s7$!#8U$AO2S37!s:1@O2S38Q2[O3O3Q2V!sD'\!s9$Q2]O2O2!yD'O3!yF,a!y<BQ!y7:!xU:5O6S39!yUBvg00f0S3:Q2k!#56&!y/,!tV;!s=:o!#6dIu!#6d3kQ2r!#6d2S3;!tWD!|@XQ30Q2u!t6&!v\;6O6S3<!|32O8!|7C!#7$$!#6x$!|;%i2F4__p!#7B$FS3=!yr311f3Q34O2Q!#79'3Q1SQ2zf4!#Oy,3>!#OY'f3O2S3?f6O2Q3?!#I|-!#7::!}B%!s+$FS3@!}K%@Q1<!}s+7O2S3Af7f@f8f6f=f?O8!}]-:!s+$;!s+$<!s+$=!s+-!}T%!}xN!u\$2!#9o%3!#Ow$Q2{O2O3!#T$&!|[%!#W<$E!#Qn%!#N]%!s='lO1S3BQ1B!#<X&!#JM1f!#L09!s+'0120f1f3f0O6!sz$W!t,0g!#MT%!t&95!t&?f0Q2CQ2C!wy$Jf1f0O!#TH$U!#P`$Uf1O1O2S3C!#Mj,!s;$Q1Uf0O1!tT$f2!#6R+S3DQ3CQ1Jf3f!#T:'Q2D!t&%f0n20010!s#$12!s-%0i2G1m!u]$Gi2H1n!s1$HS3E!tk&3D!y$$G!s+$HS3Ff!#K6$E!#U/&3GO1S3HQ1C!w\&3G!w\$5f0Q1UQ1CO!tn$!#Y#$_!s\+IQ!#X4'6!#X4,pO2Q1I!#UU%!{@/JQ1d!#Ul&3KQ!#X'/t!vW&t!s\&!sZ'LQ1i!#Up&3MQ!#Wi/w!{<&w!#W_03NQ1n!#V<&3O!#WZ/9!#P`%!#WW+3PQ1r!s>&S3Q!#WR/!#Q6$f:!sS,RQ1E!s=&S3!#KW$If;!s6&TQ!#9l'1|Q1}Q!#VK9f?!#Q{33U!ym/Q25Q26Q!s;1S3VQ!#UK$!#U<9f>!#Tw92=Q2>Q!#Sr9f=!t[5WO2Q!#R/'3WQ2@!s+$HQ2IQ3W!#Pr%9O4S3XQ3V!#<KO!#;o+!#<>+X!s+$YQ38O3!s:'[g00f!#O+%g@!sh$GO2Q2\O3!s$%Q2]!#<Mp!#9DFv!#9D'9!#<,D!#:v[3<!#<GC3:!#NS&<O2!#=g5!#LlA!se+24!se,!#;=W!#;5$!#;24!#9e%2O2S3Yf3O2Q3>Q11f6Q15f3!u,%2!s2%24!#E#,!#:{If0!t/&C!sl%!#3$$f7fC!#:u%B!#:uxQ1UQ3HO1Q2|Q3GQ3IQ3JQ3KQ3LQ3MQ3NQ3OQ3PQ3QQ3RQ!#3#$!~u/!|>@Q3=Q!#=J&C!#=J$3A!uI~!uI&O2O6!#Hy%DQ3EQ3Ff0Q3BQ1B!#=9&lQ!#8[-B!#8[,!uvR!#MX:}!#G8Z3!{PH!#Fp&S3Z!#Co-Z!{TH!#Lt+f1Q1z!z,%!#f|$!zg4Ef0Q3Y!#Lj4!wSM!yv$B!yv%1l!v~N!#MtR!x`'O2i2I1H!s3$I!s9%!s2%i2J2Hj!uy$Ji2K1!s1%Ko").
Qed.
Lemma hex_byte_at_chunk1 : forall i, (i < 622592)%N -> exists b, hex_byte_at chunk1 i = Some b.
Proof.
  intros i Hi. unfold hex_byte_at. cbv zeta. rewrite !chunk1_len.
  assert (L1 : (Uint63Axioms.of_Z (Z.of_N (2 * i + 1)) <? 1245184)%uint63 = true).
  { apply (ltall_idx _ 1216 i lt_chunk1). assert (E : Z.of_nat 1216 = 1216) by reflexivity. lia. }
  rewrite L1. cbn [orb].
  pose proof (chunk1_nyb (Z.of_N (2 * i)) ltac:(lia)) as N1. pose proof (chunk1_nyb (Z.of_N (2 * i + 1)) ltac:(lia)) as N2.
  rewrite N1, N2. cbn [andb]. eexists. reflexivity.
Qed.
Lemma ro_byte_seg1 : forall x, AddrAU.seg1_lo <= x < AddrAU.seg1_hi -> exists b, ro_byte asegs x b.
Proof.
  intros x Hx. unfold ro_byte.
  assert (WX : bv_unsigned (wa x) = x) by (unfold wa; apply unsigned_lit; lia).
  assert (RA : ro_addr asegs (wa x) = true) by (rewrite a_ro_addr, WX; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
  unfold seg_rom, memory_read. rewrite WX.
  change (Z.of_N 1) with 1. rewrite a_find_segment_1 by lia.
  replace ((AddrAU.seg0_lo <=? x) && (x + 1 <=? AddrAU.seg0_hi))%bool with false by (symmetry; apply andb_false_iff; right; apply Z.leb_gt; lia).
  replace ((AddrAU.seg1_lo <=? x) && (x + 1 <=? AddrAU.seg1_hi))%bool with true by (symmetry; apply andb_true_iff; split; apply Z.leb_le; lia).
  fold seg1. rewrite seg1_readable, seg1_base, seg1_bytes.
  set (off := Z.to_N (x - Z.of_N (Z.to_N AddrAU.seg1_lo))).
  change (N.to_nat 1) with 1%nat. cbn [segment_read_bytes segment_byte_at].
  rewrite chunk1_len. change (Z.to_N (Uint63Axioms.to_Z 1245184%uint63 / 2)) with 622592%N.
  assert (OFF : (off < 622592)%N) by (subst off; lia).
  rewrite (proj2 (N.ltb_lt _ _) OFF).
  destruct (hex_byte_at_chunk1 off OFF) as [b Hb]. rewrite Hb.
  exists b. split; [reflexivity | exact RA].
Qed.

(** the whole read-only part [AddrAU.seg0_lo, AddrAU.seg1_hi) *)
Lemma ro_byte_img : forall x, AddrAU.seg0_lo <= x < AddrAU.seg1_hi -> exists b, ro_byte asegs x b.
Proof. intros x Hx. destruct (Z.lt_ge_cases x AddrAU.seg1_lo); [apply ro_byte_seg0 | apply ro_byte_seg1]; lia. Qed.

Lemma ro_bytes_img : forall n x, AddrAU.seg0_lo <= x -> x + Z.of_nat n <= AddrAU.seg1_hi -> exists bs, ro_bytes asegs x bs /\ length bs = n.
Proof.
  induction n as [|n IH]; intros x H1 H2; [exists []; split; [exact I | reflexivity]|].
  destruct (ro_byte_img x ltac:(lia)) as [b Hb]. destruct (IH (x + 1) ltac:(lia) ltac:(lia)) as (bs & Hbs & L).
  exists (b :: bs). split; [split; [exact Hb | exact Hbs] | cbn; lia].
Qed.

Lemma bytes_at_img : forall m n x, mem_inv asegs m -> AddrAU.seg0_lo <= x -> x + Z.of_nat n <= AddrAU.seg1_hi ->
  exists bs, bytes_at asegs m x bs /\ length bs = n.
Proof.
  intros m n x MI H1 H2. destruct (ro_bytes_img n x H1 H2) as (bs & R & L).
  exists bs. split; [apply ro_bytes_at; [exact MI | lia | rewrite L; lia | exact R] | exact L].
Qed.
