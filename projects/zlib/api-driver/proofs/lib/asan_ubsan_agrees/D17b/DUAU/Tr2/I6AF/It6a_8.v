(*            (shared C5               , rules                ):                            ,                 11-15 text                         (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* b1 (                ), seat of             ,             It6a_8 on the both image (ASan + UBSan). The both fill
   loop stores a table entry as TWO u16 (`sh t5,0(a0)`, `sh (t5 >> 16),2(a0)`), so [pack2_bytes], [cell_pack2] and
   [ITM_tb_store2] are added (the three-store lemmas stay: the root entry of a new sub-table is still op byte, bits
   byte, val u16); [SVM_cells] gives the FOURTEEN slots of the both list (It6a_7). The four static tables are
   checked at the both addresses (vm_compute over the both segments). *)
(* I6AF (       ,           ,          ): the footprint-form copy of        's              (       ,         ). *)
(*         (ASan (B),           ): the memory facts of ASan inflate_table's main loop (            +0x630 ..): a table
   entry written as op byte / bits byte / val u16 (three checked stores) is one code_pack cell; ITMEM through those
   three stores (table updated) and through count[len]'s u16 store; the twelve slot cells of SVM; and inftrees.c's
   four static u16 tables (lbase / lext / dbase / dext) as cells of the ROM, checked byte by byte (vm_compute), for any
   memory that leaves the read-only range unmapped (rod6a_clear). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec SeqExec StoreOk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState Inftrees.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import Rod6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Import ItMemA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Import It6a_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Import It6a_7.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_It6a_8 () := KReplay.lz_vm "##b<I47Corelib7Numbers7BinNums1Z00I45stdpp9bitvector;definitions2bv00K!sg=N02!sD=8positive!sKI3!tw,4Init9Datatypes6option00C:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel6ZIface3arr!tD<4list00!sF=prod!sF>3nat00C<!u%Z4D17b4DUAU3Tr24I6AF6ItMemA5ITMEM!t#r6a_14SVin!uF25Logic3and00C56Stdlib6ZArith6BinInt1Z2le!y;>Z01!s`>t!s`@!yPH1!u&82eq!u%>3add!sC=mulC!sz78eq_ind_r!sa=pow!sC<6modulo!sc=divC8!xFZ7CatExec6wbytesC9!snZ2E1:SymEx2Expr2zwC4ELinuxProcessSemantics?!s<26BvBase=Z_to_le_!tU$K!|,@2!sEA1!~Os7arr_set!v;_6MemRel9!s7$_out!~Av3ITW!z?83notK!#5~B2!uUf5cells!uQj3D6A6Segs6a8s6a_segs!xIxget!s~xlen!vrf4cell!sn`SymAux6f!wc%!y777and_ind!sC86or_indK!#81;1C>!#9Lr83FXG4Walk4ITMx!t/~k6ITMx_!#6}<>pow_pos_nonneg!#9+74True!#9-=:pow!sf&C4!sJ&9micromega9SatDivModCZ_mod!sP&!sWJdiv!sW1K!#:v:1!#?\;:comparison!u<>7!sL%e!#3Q;!#A3$2I!u$5:ZM!s1';!s|%!x4$00K!sRM3!sR6=Ring!sU+5Psatz02!s{N2!s{K6!s{N1!v@B1!sr66VarMap1t!u^8!sD,!sbA!wB7!sD,!w475Tauto8GFormula08I!v/C7!sQ'0C!su;5eKind!#G'<uni!t\?4kind!u`8!t|34K!t|L!su77EnvRing5PExpr!sI8!st13Op2!wg8!sp2!#@1<!ur%!t[F7!uuF5!sJF3!sJF6!t]E3!v:I5!spE5!yM<8B!t_&!sH6!|z-CZ!sT$Checker_sou!z&?bool!#QE-!sF81!t@A=!t@0!sR6!|r&4f!{]5!#6~%or!#6X=6of_natC!#C&;length!#I\cD!sn%_!#H;/!tD<4andb!#K=<eqb!#Amwin!tC=8eqb_spec!x^<7reflect00!#@[8!#NJ$!sB<sym!uKs4parr!s{s<!vH&!v'$!}QD!#:b%4!}S>3Pol!#:W-!#S]5!~aJ1C=!#C4w:cell_pack!#=KK5!sOK7!#Hwe@!tn$write_other!#6wE7!#3375False!#4cC2!yks;!#L|%_s!#M$t;!#M$%_set".
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac mlia := Z.to_euclidean_division_equations; lia.

Lemma bv8_mod : forall a b, a mod 256 = b mod 256 -> Z_to_bv 8 a = Z_to_bv 8 b.
Proof. intros a b H. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 8) with 256. exact H. Qed.

(** a table entry's bytes: op, bits, val (u16), little-endian, are code_pack's four bytes *)
Lemma pack_bytes : forall op bits val,
  Z_to_le_bytes 1 op ++ Z_to_le_bytes 1 bits ++ Z_to_le_bytes 2 val = Z_to_le_bytes 4 (code_pack op bits val).
Proof.
  intros op bits val. unfold code_pack. rewrite !wrap8_mod, wrap16_mod.
  cbn [Z_to_le_bytes app]. rewrite !Z.shiftr_div_pow2 by lia.
  f_equal; [|f_equal; [|f_equal; [|f_equal]]]; apply bv8_mod; mlia.
Qed.

Lemma code_pack_rng : forall op bits val, 0 <= code_pack op bits val < 2 ^ 32.
Proof. intros. unfold code_pack. rewrite !wrap8_mod, wrap16_mod. mlia. Qed.

Lemma bytes2_eq : forall a b, a mod 2 ^ 16 = b mod 2 ^ 16 -> Z_to_le_bytes 2 a = Z_to_le_bytes 2 b.
Proof. intros a b H. cbn [Z_to_le_bytes]. rewrite !Z.shiftr_div_pow2 by lia. f_equal; [|f_equal]; apply bv8_mod; mlia. Qed.
Lemma bytes1_eq : forall a b, a mod 2 ^ 8 = b mod 2 ^ 8 -> Z_to_le_bytes 1 a = Z_to_le_bytes 1 b.
Proof. intros a b H. cbn [Z_to_le_bytes]. f_equal. apply bv8_mod. exact H. Qed.

(** both: a 4-byte value as its two u16 halves *)
Lemma pack2_bytes : forall e, Z_to_le_bytes 2 e ++ Z_to_le_bytes 2 (e / 2 ^ 16) = Z_to_le_bytes 4 e.
Proof.
  intros e. cbn [Z_to_le_bytes app]. rewrite !Z.shiftr_div_pow2 by lia.
  do 2 f_equal. f_equal; [|f_equal]; apply bv8_mod; mlia.
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(** the three stores of one entry, read back as one 4-byte cell *)
Lemma cell_pack3 : forall m a op bits val, 0 <= a -> a + 4 <= 2 ^ 64 ->
  cell s6a_segs (wbytes (wbytes (wbytes m (zw a) (Z_to_le_bytes 1 op)) (zw (a + 1)) (Z_to_le_bytes 1 bits))
                        (zw (a + 2)) (Z_to_le_bytes 2 val)) a 4 (code_pack op bits val).
Proof.
  intros m a op bits val Ha Ha4.
  set (M1 := wbytes m (zw a) (Z_to_le_bytes 1 op)).
  set (M2 := wbytes M1 (zw (a + 1)) (Z_to_le_bytes 1 bits)).
  set (M3 := wbytes M2 (zw (a + 2)) (Z_to_le_bytes 2 val)).
  assert (R2 : rdn s6a_segs M3 (zw (a + 2)) 2 = Some (Z_to_le_bytes 2 val))
    by exact (cell_write_same s6a_segs M2 (a + 2) 2 val ltac:(lia) ltac:(lia)).
  assert (R1 : rdn s6a_segs M3 (zw (a + 1)) 1 = Some (Z_to_le_bytes 1 bits)).
  { unfold M3. rewrite rdn_wbytes_skip by (rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat]; lia).
    exact (cell_write_same s6a_segs M1 (a + 1) 1 bits ltac:(lia) ltac:(lia)). }
  assert (R0 : rdn s6a_segs M3 (zw a) 1 = Some (Z_to_le_bytes 1 op)).
  { unfold M3. rewrite rdn_wbytes_skip by (rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat]; lia).
    unfold M2. rewrite rdn_wbytes_skip by (rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat]; lia).
    exact (cell_write_same s6a_segs m a 1 op ltac:(lia) ltac:(lia)). }
  unfold cell. rewrite <- pack_bytes. rewrite app_assoc.
  change 4%nat with ((1 + 1) + 2)%nat.
  apply rdn_app; [apply rdn_app|].
  - exact R0.
  - rewrite <- (zw_add_nat a 1). exact R1.
  - rewrite <- (zw_add_nat a (1 + 1)). exact R2.
Qed.

(** both: the two u16 stores of one entry, read back as one 4-byte cell *)
Lemma cell_pack2 : forall m a lo hi e, 0 <= a -> a + 4 <= 2 ^ 64 ->
  lo mod 2 ^ 16 = e mod 2 ^ 16 -> hi mod 2 ^ 16 = (e / 2 ^ 16) mod 2 ^ 16 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a) (Z_to_le_bytes 2 lo)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (a + 2)) (Z_to_le_bytes 2 hi)) a 4 e.
Proof.
  intros m a lo hi e Ha Ha4 Hlo Hhi.
  rewrite (bytes2_eq lo e Hlo), (bytes2_eq hi (e / 2 ^ 16) Hhi).
  set (M1 := wbytes m (zw a) (Z_to_le_bytes 2 e)).
  set (M2 := wbytes M1 (zw (a + 2)) (Z_to_le_bytes 2 (e / 2 ^ 16))).
  assert (R2 : rdn s6a_segs M2 (zw (a + 2)) 2 = Some (Z_to_le_bytes 2 (e / 2 ^ 16)))
    by exact (cell_write_same s6a_segs M1 (a + 2) 2 (e / 2 ^ 16) ltac:(lia) ltac:(lia)).
  assert (R0 : rdn s6a_segs M2 (zw a) 2 = Some (Z_to_le_bytes 2 e)).
  { unfold M2. rewrite rdn_wbytes_skip by (rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat]; lia).
    exact (cell_write_same s6a_segs m a 2 e ltac:(lia) ltac:(lia)). }
  unfold cell. rewrite <- pack2_bytes.
  change 4%nat with (2 + 2)%nat.
  apply rdn_app.
  - exact R0.
  - rewrite <- (zw_add_nat a 2). exact R2.
Qed.

(** both: the low byte of a u16 cell (`lbu t2,0(a0)` reads extra[idx]'s low byte: the entry's op) *)
Lemma cell2_lo_byte : forall m a v, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m a 2 v ->
  exists bs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a) 1 = Some bs /\ bytes_le_to_Z bs = v mod 2 ^ 8.
Proof.
  intros m a v H. unfold cell in H.
  pose proof (rdn_firstn s6a_segs m 2 (zw a) _ 1 H ltac:(lia)) as R.
  cbn [Z_to_le_bytes firstn] in R.
  exists [Z_to_bv 8 v]. split; [exact R|].
  exact (bytes_le_to_Z_of_Z 1 v).
Qed.

Section Walk.
Context {M0 : word -> option byte} {S lo codes pb F s1 : Z} {lens : arr}.
Variable B : itb M0 S lo codes pb F s1 lens.
Let HS := ib_S _ _ _ _ _ _ _ _ B. Let HF := ib_F _ _ _ _ _ _ _ _ B. Let Hs1 := ib_s1 _ _ _ _ _ _ _ _ B.
Let Hpb := ib_pb _ _ _ _ _ _ _ _ B.
Let HdSF := ib_dSF _ _ _ _ _ _ _ _ B. Let HdSs := ib_dSs _ _ _ _ _ _ _ _ B. Let HdFs := ib_dFs _ _ _ _ _ _ _ _ B.

(** ITMEM but the table's cells: kept by any write inside the table's range *)
Definition ITMx (CB : Z) (m : word -> option byte) (cnt wk : arr) (nxt bt : Z) (SV : list (Z * nat * Z)) : Prop :=
  agree_out (ITW S pb F s1) M0 m /\ (forall x, M0 x <> None -> m x <> None)
  /\ cells s6a_segs m (S + 808) 2 2 288 (arr_get wk) /\ arr_len wk = 288
  /\ (forall i, 0 <= i < 288 -> 0 <= arr_get wk i < 65536)
  /\ cells s6a_segs m (F + 32) 2 2 16 (arr_get cnt) /\ arr_len cnt = 16
  /\ (forall i, 0 <= i < 16 -> 0 <= arr_get cnt i < CB)
  /\ cell s6a_segs m (S + 160) 8 nxt /\ cell s6a_segs m pb 4 bt
  /\ fcells s6a_segs s1 m SV.

Lemma ITMx_w : forall CB m cnt wk nxt bt SV (b : Z) bs,
  ITMx CB m cnt wk nxt bt SV -> SVin SV -> S + 1384 <= b -> b + Z.of_nat (length bs) <= S + 7160 ->
  ITMx CB (wbytes m (zw b) bs) cnt wk nxt bt SV.
Proof.
  intros CB m cnt wk nxt bt SV b bs H HSV Hb1 Hb2.
  destruct H as (AG & GR & Cw & Lw & Bw & Cc & Lc & Bc & Cn & Cb & Fs).
  unfold ITMx. split.
  { apply agree_out_wbytes; [exact AG | lia | lia |]. unfold ITW.
    do 3 apply sub_franges_later. apply sub_franges_here; lia. }
  split; [intros x Hx; apply wbytes_grows; apply GR; exact Hx|].
  split; [apply cells_write_other; [exact Cw | ..]; lia|]. split; [exact Lw|]. split; [exact Bw|].
  split; [apply cells_write_other; [exact Cc | ..]; lia|]. split; [exact Lc|]. split; [exact Bc|].
  split; [apply cell_write_other; [exact Cn | ..]; lia|].
  split; [apply cell_write_other; [exact Cb | ..]; lia|].
  unfold fcells in *. rewrite Forall_forall in Fs |- *. intros [[o w] x] Hin. specialize (Fs _ Hin). specialize (HSV _ Hin).
  cbv beta iota in Fs, HSV |- *. apply cell_write_other; [exact Fs | ..]; lia.
Qed.

(** one table entry stored as op / bits / val: the table updated with code_pack *)
Lemma ITM_tb_store3 : forall CB m cnt wk tb nxt bt SV j op bits val a,
  ITMEM M0 S pb F s1 CB m cnt wk tb nxt bt SV -> SVin SV -> 0 <= j < 1444 -> a = S + 1384 + 4 * j ->
  ITMEM M0 S pb F s1 CB
    (wbytes (wbytes (wbytes m (zw a) (Z_to_le_bytes 1 op)) (zw (a + 1)) (Z_to_le_bytes 1 bits))
            (zw (a + 2)) (Z_to_le_bytes 2 val))
    cnt wk (arr_set tb j (code_pack op bits val)) nxt bt SV.
Proof.
  intros CB m cnt wk tb nxt bt SV j op bits val a H HSV Hj ->.
  destruct H as (AG & GR & Cw & Lw & Bw & Ct & Lt & Bt & Cc & Lc & Bc & Cn & Cb & Fs).
  assert (X0 : ITMx CB m cnt wk nxt bt SV) by (unfold ITMx; tauto).
  assert (X3 : ITMx CB (wbytes (wbytes (wbytes m (zw (S + 1384 + 4 * j)) (Z_to_le_bytes 1 op))
                                       (zw (S + 1384 + 4 * j + 1)) (Z_to_le_bytes 1 bits))
                               (zw (S + 1384 + 4 * j + 2)) (Z_to_le_bytes 2 val)) cnt wk nxt bt SV).
  { apply ITMx_w; [apply ITMx_w; [apply ITMx_w; [exact X0 | ..] | ..] | ..]; rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat]; first [exact HSV | lia]. }
  destruct X3 as (AG3 & GR3 & Cw3 & Lw3 & Bw3 & Cc3 & Lc3 & Bc3 & Cn3 & Cb3 & Fs3).
  unfold ITMEM. split; [exact AG3|]. split; [exact GR3|]. split; [exact Cw3|]. split; [exact Lw3|]. split; [exact Bw3|].
  split.
  { intros i Hi. rewrite arr_get_set. destruct (Z.eqb_spec j i) as [<-|Hne].
    - replace (arr_inb tb j) with true by (symmetry; apply arr_inb_spec; lia). cbn [andb].
      apply cell_pack3; lia.
    - cbn [andb].
      pose proof (Ct i Hi) as C.
      apply cell_write_other; [apply cell_write_other; [apply cell_write_other; [exact C | ..] | ..] | ..];
        rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat]; lia. }
  split; [rewrite arr_len_set; exact Lt|].
  split; [intros i Hi; rewrite arr_get_set; destruct (_ && _); [apply code_pack_rng | apply Bt; exact Hi]|].
  split; [exact Cc3|]. split; [exact Lc3|]. split; [exact Bc3|]. split; [exact Cn3|]. split; [exact Cb3|]. exact Fs3.
Qed.

(** both: one table entry stored as two u16 (xl, xh): the table updated with the entry e they pack *)
Lemma ITM_tb_store2 : forall CB m cnt wk tb nxt bt SV j e xl xh a,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF.ItMemA.ITMEM M0 S pb F s1 CB m cnt wk tb nxt bt SV -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF.It6a_1.SVin SV -> 0 <= j < 1444 -> a = S + 1384 + 4 * j ->
  0 <= e < 2 ^ 32 -> xl mod 2 ^ 16 = e mod 2 ^ 16 -> xh mod 2 ^ 16 = (e / 2 ^ 16) mod 2 ^ 16 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF.ItMemA.ITMEM M0 S pb F s1 CB (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a) (Z_to_le_bytes 2 xl)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (a + 2)) (Z_to_le_bytes 2 xh))
    cnt wk (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_set tb j e) nxt bt SV.
Proof.
  ltac2:(KReplay.run1z (kr_t_It6a_8 ()) [] "#,WXp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p'2p'3g0000S10g000NS11g0011S12g001OS13Q!s%1g0024S14O1O1S15O1S16O1S17O1S18O1S19O1S1:O1S1;g002YQ11Q12Q16!sY%<O1S1=pB1000g003;S1>Q!s%&0Q!tV$4OS1?g004oS1@Q1@!s<%5OS1AO2Q10O2O1!sS%!s%+g005nS1Bp,2M0p,1Sp,2pbp,1Fp,2s1f<f;f:f9f8f7f6f5O=g007GS1Cf6O1g008_S1Dg009:S1Eg009VS1Ff6O2S1Gg00:4S1Hf6g00:PS1I!v%+:nS1J!v:'J!s+'!s/%!vA&KO1!s$3S1LO2O2g00;SS1MQ10f3g00;mS1NQ1Np,1SQ!t3'!t$7KO1S1O!s|5PO2S1Qg00<JS1R!si$!wg$Sf7O2O2S1TO3g00<gS1U!vU$NQ1QQ1RQ1Sf8O2S1V!v}$Q1DQ1EQ1F!s;%WQ1Hf8g00=ES1X!tg'!uT&Y!s6$!xf$ZO2S1[O2O2Q!uJ$g00=bS1\f8Q1XQ!sP&!y=$]O2S1^O2S1_Q1\f9Q1^O2O3!s]%Q!s;$g00>BS1`f:!sC$!sH+!xO<Dg00>_S1aQ1afCg00?gS1bf3!xL$A1S1cg00AnS1dQ1dg00BMS1e!u:%ff:O2S1gO3Q1bQ1Nf3Q1Y!yz%cQ1ff9O2S1hO3fBfAg00BlS1iQ10f@f<f;O4S1jf?f>f=O!{<&!s+/i201apB012!vu-7O2S1kQ1Hf7Q!vP/Q1\f7!ua$S1lQ1_!v1,lQ1\Q1`!vI&!v++Dg00DDS1mg00EQ!v45O4S1n!vP$fB!sV$Q!}J$FhS1o!t%$=!sC%0!vD$GAS1pQ!}W%qO3O1S1rQ!sO'fDf1O1Q!s?%!uR'11xpB1121!tY%GcS1sg00HlS1tfB!{1A!s5+!y`&uO1S1v!{;22S1w!yQ$f!sl1!sc+5!sc%x!{m/yg00JGS1z!wk$O2O7!up$!zR&K_S1{!s@&Q1y!v5&!wd-0O2S1|Q1Hf0Q1y!|G%}!sE+Q!s}%Bf1O3S1~O2Q1HQ1~!tm7!s%29!tl$20!uY2!s;$1O2O2!vt'21i!vt$2!tC$sQ!vj%QQ1SQ!z|$Q1f!s\%2Q1L!t^&?!u]0Q!uX%?O2Q1L!uX0!uN'L!uN$23!uN3A!uN$24!uN%24!z^&!{9+!td3Np,1FQ!~Z$25!wp']!ss'!tc7AO2Q1]!tc8]!tc%6!tc3C!tc%7!tc&7fE!tb6g00M7S28Q!z9<3Q!#63-S29O2S2:!vr'!s%$22O1S2;O1S2<O1S2=O1S2>f>O5Q1DQ!t'&!|r$Q22f=O5g00N?S2?Q1t!#46$Bf<O4O2!s$9!#4n>Q!#4i%!#42$!#7?+<!v3%@O1Q!#4Q+Q2@!#4R'!#4H%Q!#45+f6Q1mQ!~X'D!~X'Q!~,/G!~,4!~$+!xL&EQ!}2,y!wP'O2S2A!xC5!s>$B!|]0!|A4E!x4%!sQ$D!x7$CQ!{_/!yt3E!{Z&!{M/B!yh7B!{M1!{;5D!tH%E!yV&E!{;@EQ!{/5DO2S2F!tH5!s>$G!{5/!z{5F!tK%HO2S2I!tN$HfH!tM7!yt%EQ2:Q2>fA!z1/E!z1+@O5Q!z+-Ef?!z+?!xd4H!xdDF!xd0!uk12G!xP5!uJ'!x9@F!x90!yW12B!x'5!y6+!wo?F!wo6E!y67E!#3x0!wi5G!wi%J!y6&JfI!wf=F!wf&B!wf/F!wf+A!wf1Ff@!wf;!~j>H!~j&G!~j3@O!~j$K!#@%'>!#>F$!~q%K!#@E0=O2O3fFfEQ!#@=$Df@f?O4fCfBfAO=f0!y33J!y3DI!~q6GO2S2L!w<5!s>$M!~qAI!w?%NO2S2O!wB$N!y^@I!~q6F!xa7F!~qCH!tH%P!xa&P!z$@I!z$6!~-$Q!tH5!s>$R!z-AJ!tK%SO2S2T!tN$SfL!z1=I!z1&E!z1/I!z1+D!z11IfC!z1=!uH'J!~D1!u>02R!~D6!tu&!wd@J!~D1!y&02M!~D6!xa'!wB?J!wB6I!xa7I!~DCK!w<%U!xa&UfM!w9=J!w9&F!w9/J!w9+E!w91JfD!w99!~B>L!~B&K!~B3DO!~B$V!}~+B!~B/V!~B1A!~B$JfI!~B&HfDfCO4fGfFfE!~B%!vd$L!}o6JO2S2W!vg5KO2S2X!}oAM!vj%YO2S2Z!vm$Y!y1@M!y11!tD6J!}hCL!tA%[!x,&[!yL@M!yL6L!yL7LO2S2\!yOAN!tH%]O2S2^!tK$]fP!yR=M!yR&I!yR/M!yR+H!yR1MfG!yR;!|J+\!}G6!tW&!w<@N!#6,5K!u|12X!}N6!x@'!w$?N!w$6M!w$7M!}NCO!v}%_!xG&_fQ!vz=N!vz&J!vz/N!vz+I!vz1NfH!vz7!}L>P!}L&O!}L3HO!}L$`!}0+F!}L/`!}L1E!}L$NfM!}L&LfHfGO4fKfJfI!}L%!v?-NO2S2a!|~AQ!vB%bO2S2c!vE$b!xh@Q!xh6N!xh2a!|~AP!tA%d!w]&d!x|@Q!x|6P!x|7P!x|CR!tE%eO2S2f!tH$efT!y#=Q!y#&M!y#/Q!y#+L!y#1QfK!y#9!|h/!tD&!v~@R!v~6O!uf7O!#5,6!x1+!vq?R!vq6Q!t17Q!vqCS!vq%g!x8&gfU!vn=R!vn&N!vn/R!vn+M!vn1RfL!vn5!|m>T!|m&S!|m3!#W5%h!|Q+J!|m/h!|m1I!|m$RfQ!|m&PfLfKO4fOfNfM!|m%!|R7T!u}%iO2S2j!v$$i!xR@U!xR6R!wG7R!xR8!t1'!xR?U!xR6T!t17T!xRCV!uS%k!xR&kfX!xR=U!xR&Q!xR/U!xR+P!xR1UfO!xR7!u9'V!vD6S!u97SO!#=wAU!u9%l!u9&l!vX@V!vX6UO2S2m!tH5U!v[CW!tH%n!tH&nfY!v[=V!v[&R!v[/V!v[+Q!v[1VfP!v[3!|,>X!|,&W!|,3PO!|,$o!{i+N!|,/o!|,1M!|,$VfU!|,&TfPfOO4fSfRfQ!#DB,X!#Br0!vW6V!wyCX!vW%p!vW&p!wy@Y!wy6X!y@7X!wvCZ!tE%q!tE&qf\!wv=Y!wv&U!wv/Y!wv+T!wv1YfS!wv5!tl1W!v3CY!tl%r!tl&r!v3@Z!v36Y!v37YO2S2s!v6A[!tH%t!tH&tf]!v6=Z!v6&V!v6/Z!v6+U!v61ZfT!v61!{+>\!{+&[!{+3T!{+%u!zh+R!{+/u!{+1Q!{+$ZfY!{+&XfTfSO4fWfVfU!#Az,2s!wTA\!v2%v!v2&v!wT@]!wT6\!wT7\!zaC^!tE%w!tE&wf`!wQ=]!wQ&Y!wQ/]!wQ+X!wQ1]fW!wQ3!uq:]!tR%x!tR&x!uq@^!uq6]!uq7]!uqC_!tE%yO2S2z!tH$yfa!ut=^!ut&Z!ut/^!ut+Y!ut1^fX!ut/!zE>`!zE&_!zE3X!zE%{!z%+V!zE/{!zE1U!zE$^f]!zE&\fXfWO4f[fZfY!#?R&!#>0%!uc&!w,@a!w,6`!w,7`!w,Cb!w,%|!xL&|fd!w&=a!w&&]!w&/a!w&+\!w&1af[!w&1!u3'b!u36a!u37a!u3Cc!u3%}!u3&}fe!u3=b!u3&^!u3/b!u3+]!u31bf\!u3,!y5>d!y5&c!y53\!y5%~!xq+Z!y5/~!y51Y!y5$bfa!y5&`f\f[O4f_f^f]!#<Z,d!vX6c!vX7d!vXCf!vX$30!vX%30fh!vX=e!vX&a!vX/e!vX+`!vX1ef_!vX/!tf1e!tfCg!tf%1!tf&1fi!tf=f!tf&b!tf/f!tf+a!tf1ff`!tf'!x>>h!x>&g!x>3`!x>$3!wz,^!x>-32!x>1]!x>$ffe!x>&df`f_O4fcfbfa!#Th3g!v3Cj!v3%3!v3&3fl!v3=i!v3&e!v3/i!v3+d!v31ifc!v3,!tL:k!tL%!#}b%34fm!tL=j!tL&f!tL/j!tL+e!tL1jfd!tL%!wW>l!wW&k!wW3d!wW%5!w;+b!wW/5!wW1a!wW$jfi!wW&hfdfcO4fgfffe!#6~'!uq4m!uq%6!uq&6fo!uq=m!uq&i!uq/m!uq+h!uq1mfg!uq'!sR'n!sg&j!sg/n!sg+i!sg1nfhO4!vX@p!vX&o!vX3!~I$S37!v<+f!vX/7!vX1e!vX$nfm!vX&lfhfgO4fkfjfi!vX$!tw%p!u4&l!u4/q!u4+l!u41qfk!u4%!sP'r!sP+m!sP1rflO4!u\>t!u\&s!u\3!|2$S38!u@+j!u\/8!u\1i!u\$rfq!u\&pflfkO4fofnfm!u\-t!tu+o!tu1ufoO4g00OIS39Q1HQ1Fp,1SO2S3:!yl'!$45;!s%2J!$4>,3;!$1^4!s?%<O2S3=!$:r,!sc'!sY'S3>O1S3?O2S3@O2S3A!#3|&\!tW%]O2S3BQ1FO3S3CO2S3D!ty$!$'z+v!#4C%!#x/0x!#x/Cv!#m>5t!#:F6tO2!#c8@v!}8%!$&R%3E!#Ya?v!#;e5u!tE7u!#6pBw!tE%F!tE&Ffy!~W=v!{`&r!{`/v!y?+q!y?1vfp!#XV4!~g$3:Q3DQ!yT-FO2S3G!yT/FQ29O2S3HQ!x@%I!x@/!$5V%3J!x@&KO2S3L!x@2x!x@8z!x@Dx!x@6vO2S3M!v|5v!xC&S3N!xF<x!w#%O!w#&O!xF6S3P!tN/!xI5wO2S3!#|&5w!xL&S3R!xO<y!tN%S!tN&Sf{!tM5T!x=,x!xR&t!xR/x!xR+s!xR1xfr!xR;GQ3L!xR-2s1O2S3U!xS-2s1Q1IQ20O1S3VO2S3W!x\&X!x\-!sL$!x]$Y!x]&!s3$[!x]2z!x]8|!x]Dz!x]6x!|X7x!}wCz!w/%\!w/&\!}w@z!xT6yO2S3]!tH5!s>$^!}}A{!tK%_O2S3`!tN$_f}O!~$<z!xT&v!xT/z!xT+u!xT1zft!xT;UQ3[!xT$EQ1FfuO2S3aQ1HfuQ1L!#;<$!wj-|!wj8~!wjD|!wj6zO2S3b!vK5!s>$c!}L&d!ws<|!vN%eO2S3f!vN$!#n~6S3g!tT/!wy5{O2S3h!tT5{!}O+i!wy<}!tQ%j!yF&jp+01@!tP5k!wg,|!w|&x!w|/|!w|+w!w|1|fv!w|;!wi$v!wi%!x'+vO2S3l!s@&[!x'4~!x'7p+01A!x-D~!x-6|!|r7|!|rC~!vR%m!vR&m!|r@~!ww6}O2S3n!tH5!s>$o!|r@!wf$!tN%pO2S3q!tQ$pp+01BO!|x<~!wz&z!wz/~!wz+y!wz1~fx!wz;!w`$w!w`%39Q3AQ3C!wi1!wS$!wl;C!wlC!sd$!wo6~O2S3r!vP5!s>$s!|w&t!wx;!y7'3S3!~{$v!vS$u!|z8w!tZ2!x+4!|0&S3x!t]4!sA&!}'&y!x2?!$PX$3z!yZ&zp+01D!t\5{!wu+!t\&!x5$|!x5-!s>$!x8+{!x80!un%z!x;;!x'$39Q3IQ3K!x45C!x4;E!x4GC!x45!y1%2S3|!vX8A!}-B!yW'3S3!#\p%3}!}1?!tT%!x-8!$Jo6!s>&S3~!}7D!$Jx$40O2S41Q1HQ4!s=$FO!}7;!tY&!x'$~!x'2C!x'+}!x'4Cf|!x';!wz$39Q3XQ3Z!x'5E!x';G!x'GE!x'9CO2S4!vX9!sA$3!}?%44!x1?!$Ow$45O2S46!v[$5!}?747!t`2!x78DO2S48!t`8D!}?'49!x:?!$Ng$4:!yh%4:p+01!$Ng3S4;!wz0!$Nm%p!zt$!x=1!$Ns'p!~k$!x@3Ef~!x@;XQ3Zg00OfS4<!uC%!sq%!#R#96O1S4=!#QY'2O3S4>!s^@JQ!sV3?!yO5G!yO;I!yOGG!yO9E!|~:E!~Q&S4@!yI?!$Nh$4A!wj&A!~TCG!yC9FO2S4B!tW8!sA$C!~WD!$J^$4!z4$E!tZ$Dp+01JO!~W?G!yC,C!yC2G!yC/B!yC4Gp!yw$!yF94>Q4<Q1EQ3H!#XI%4F!s5$=!#R&%4G!xL5H!xL;J!xLGH!xL0!vi14C!#7c4!vB'!~>8H!t%2!wy8GO2S4I!wy8!sA$J!~A&K!w|?!$P~$4LO2S4M!t`$Lp+01K!tb5N!wd0H!x#,D!x#2H!x#/C!x#4H!x>%!x#:F!x#'W!x#'O!x#'!#QW$4P!x$5I!x$;K!x$G!$Tq0!vp14J!x$6!vF&!x$8Q!t%2!x$8HO2S4R!x$8!sA$S!x$&T!x$?!$S9$4UO2S4V!t`$Up+01!$S<3S4W!we0I!x$,E!x$2I!x$/D!x$4I!x?%!x$:O!}%-!wq&X!x8+!}&$Y!x$5J!x$;L!x$G!$Tb0!vp14S!x$6!vF&!#5zBJ!w}9IO2S4Z!w}8!sA$[!#5zC!$Sw$4\O2S4]!tZ$\p+01!$S}<!t\&!ww'F!ww2J!ww/E!ww4J!x6%!ww:Xg00PBS4^!wZ2K!wZ;M!wZ:S4_!v]0K!w]1ZO7S4`!w`-[!#:v%a!wc1!v/&!|e8b!t/2!wf8JO2O7S4c!wf6J!#A#'d!wf?!$SX$4e!#<;%ep+01N!t\5f!wK0K!wf,GO5S4g!sD1!wi/FO5S4h!wl2K!x'%4S4iO2S4jO2S4kO2S4lO2S4mO2S4nO2S4oO2S4pO2S4qO2fuQ4^Q4_Q4qfq!s1$`Q4pfm!s1$aQ4ofi!s1$bQ4nfe!s1$cQ4mfU!s1$dQ4lfQ!s1$fQ4kfM!s1$gQ4jfI!s1$hQ4ifEfDO4!s$5S4ri233H15pB0123Q4YQ4r!s2%p,4HdFsO6S4si243H14!s?$4Q4PQ4s!s2%!sK$S!sK$ti253H13!s?$5Q4GQ4t!s2%!sK%FO6S4ui262H!so%6Q4?Q4u!s2%p,3HpbO6i273H12!s;$7i282H!s2%8f8O5i293H11!s7$9i2:2H0!s2$:!sC%;3H1!s7%;i2<2H9!s2$<!sC%=2H8!s6$=i2>2H7!s2$>fnO5i2?2H6!s6$?i2@2H!v'%@fnO!s0%6i2A2H!uO%Ap,3Hs1!s@&8i2B2H!t_%Bp,2HF!s?&:i2C1H!s1$Cp,2HSO5g00P]S4vfwfvfuftfrfqfpO7S4weQ4wg00R>S4xfxQ1afw!#s~2pO2O2S4y!#sb'!y^$zO3S4{!sv$s!#sn$NQ4yQ1YO2S4|!sP&!z5$}Q4xfx!tJ&!sR%4yQ4zf0fjQ1CfqO1eS4~g00SaS50Q1YQ3?O2S51Q1H!|g$YO2S52!|u&3?!|f%1FQ3@!|b'S53!s/'4!}E'!s\$5g00TIS56g00TeS57!t,%f1O3pB0000i2D2H!%+x$DS58Q55Q56!t9'@!}j0DS59g00UIS5:fq!%+~$5;!sR%fqO!to'!s>%<!s4'\fs!%,-$!sq,!tv$=Q!ub%1ZO2S5>Q!uW+!s7%?!us'[!uZ,@!s/'A!tu&!uE%1Z!uE,!u?'B!u?0!sk,!u?'Cg00V:S5Dft!u#&E!u?&tO2Q!u4,`fv!u48FQ5:!#vs+5G!sV%!#BL$!sb'!s@$H!vj'B!si3I!uw'!sN$JQ52Q5H!ul'^!ul,K!s/'L!ul1]!ul5M!sH'<!ud1N!t|%!vz'O!t|+FO2Q5?!tq'J!tq3PQ5:fx!v?&Q!v?&x!v?0\fz!v?8RQ5QQ5RQ5:Q1`f{!sj&S!s-&T!se&5S!ss1Q1`f}!%3R,!s{2U!u>$!#p9'5V!u?'2s1!u@0Y!s`3Wf6g00VkS5Xg00WEg00Wk!|5'O2Q52eS5YO1S5ZQ5Kf;Q!s3%[Q5@f?!s3&\Q53p-0!s%/Q1!s%3g00XLS5]g00XlS5^g00YXS5_g00ZDS5`!sL$eO2S5ag00ZmS5bg00[YS5cQ10Q5aQ!sJ%2>O2S5dO3g00\BS5eO2O2S5fQ5]Q5^Q!s/[g00\nS5gQ5^O1O3!s$1S5hQ1?!sA$g00]NS5i!tb$!s+,g00]lS5jQ10O1f3g00^JS5kQ10f5O2S5lO4S5mf2Q!s:%4O2O4f1Q!sn4!sF&6O2S5nf6Q!sx&O4S5o!s5/!s2/O4S5pg00^hS5q!s:$g00_FS5rg00_jS5s!s;'`US5tg00a4S5uQ5ug00aTS5vQ5rQ!sL&Q5tQ!sB$Q5vg00b4S5w!sB;XS5x!ur%cCS5y!x0$FO2S5zg00cfS5{g00dMS5|!sA$vO2O4g00e0S5}O7S5~Q1pQ5uO1!tN:Q!tI9Q!tD$Q5zQ!t/$ePS6!yz$!tP&YO2S6!%F@$7!x9$4Q!t=$62!t=,!s~DQ!u&%4=O2!sf&O8O8S63!u%Bg00f3S64!t-9~g00fWS65!sE7f8O6S66O7S67!v7C!t/;!uNK1!%D?%2S68!v>+9Q!tg:9O6S6:O7S6;!uuEg;S6<!tlTg00g_S6=!tw$!tq%5O2S6>!xD&29O2S6?O3S6@!u=-uO2S6A!u8&!uuA!t&%6A!sw&3VO2S6BO3S6CQ5{Q6>!xV'7S6D!wFD!uXUQ!t6%!u/&4O2S6E!u/OE!u/'<O2S6FO3S6G!u/$A!u/-H!u/x!w8$!t|KG!vl4I!{4yg00hBS6J!ux,S6K!{%;:O6S6LO7S6M!|jz6J!ul,S6N!tW;;O6S6OO7S6P!tW~!wr'S6Q!tW;<O6S6RO7S6S!#5nH!zF21PO2O3S6T!x^$!sB%Tg00hiS6UQ!#75+SO2S6VQ68O3O3S6W!#6M,!s$1g00iL!tN,vO2S6Xg00inf0f2Q5Xg00j`S6Yg00k@S6ZO2Q1MQ!s6%`f0f2O2Q6ZO3dg00lL!tK$Ff1O3O4S6[i2E4__ffpB212Ei2F8__varmap!s8$Fi2G5__wit!s5$Gi2H4__x!#M]$Hi2I4__x!#O]$Ii2J4__x!#N;$Ji2K4__x!#PN$Ki2L4__x!#N0$Li2M4__x!#O/$Mi2N4__p!sz%Ni2O4__p!sz%Oi2P4__p!sz%Pi2Q4__p!sz%Qi2R4__p!sz%R!#BGC!#Ed%4!#Do%k!#Cv/6\!#W>'f5O2S6]f7O2S6^!s=,3O2S6_f9O2S6`g00lkS6a!sB$Nf5Q29O2f6!#IB%Nf6Q3VO2f5O2O2S6bQ!sP+7!#6`%c!tW$!s:%4!#4k%d!%X,%6e!sV/!#81$ff5!sV+5!sV&g!sV'h!tt$HQ1F!tm%if>O2S6jQ1DQ6if@O2S6k!sJ,8O2fBO2S6l!sw&9!zt$S6mQ1NQ6m!#Q~%:!t'%n!#GA0!s+P12H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$Rf0Q3DQ3LQ3[Q!#i8$C!$5V%!#iE$Q1[O2S6oQ1`!s6&^O2S6!$,R$!#[0$,1F!s^$p,1Sf<fyf{!#X{%!#X]%!#X?%!#V%$p,2HF!#UZ$DS6qi2S7__arith!{d$Si2T7__sat15!s7$Ti2U!s7&2!s7$Ui2V6!s7$8!s6$Vi2W!s6%!sF%Wi2X!s6%3!s6$Xi2Y!s6%4!s6$Yi2Z!s6%!t/%Zi2[!s6%6!s6$[i2\!s6%7!s6$\!t4']!s<%9!s6$]i2^!te&0!s7$^i2_!s7&1!s7$_!t|'`!s=&!t]%`i2a!s7&!t^%a!u]%!y=$QQ4yO2eQ1UQ1AQ1f!s+$EQ1N!#XK/q!yK%rg00mES6sf0O1O2!#y$:!s%5uO1S6tO!$Kw66uO2S6vO2i2b1n!~T$bQ51Q54Q58Q59Q5;Q5=Q5>Q5AQ5BQ5CQ5EQ5FQ5GQ5IQ5JQ5LQ5MQ5NQ5OQ5P!#Q#&!s+%TQ5UQ5VQ5WQ5ZQ5KQ5[Q5@Q!#O'HQ!#Lw+Q5pQ!#K5%!#:_;!#GTBQ!#Fh[6:!#:KA8Q6J!#9y&LO2S6w!#;Y'xO7S6y!tGD!#D3D!#BLD!#A1D!#?uD!#>fD!#=WPWQ61O3S6z!#=O,!#=k&6u!#=k${!#=<;Q6XQ6[!|=$E!s+$F!s+$G!#;o$!#;g$!#;_$!#;W$!#;O$!#;G$!#;?$!#;7$!#;/$!#;#$!#:wJ6\Q6^Q1Df9Q1Hf3Q!%^S%6|Q6bQ6eQ6hQ6jQ6kQ!#8?&Q6n!#Ov%}!#8M$!|i%~!#88~!#88MEQ!#7[%O2Q6oQ!#7vi7!#5b$S!#5%$!#5W$!#6=$!s+$W!s+$X!s+$Y!s+$Z!s+$!xB%\!sP-]!s+$^!s+$_!sn-`!s+$!#61-NQ4yQ6sQ1fO1S71O2Q6vO2eg00meS72Q1<Q4zO2g00nES73!#gR%O6O=Q4~!#51~!#51~!#51d;!#42~!#42~!#42]!#JM$z!#3f~!#3fa6`!#3U86mQ6}!#3@~!#3@@Q6q!v$$!~6~!~64QQ4|!#AA;6r!#6Z$74Q!#A5'6vO!#L?$!#@?~!#@?~!#@?e!#?@~!#?@~!#?@dz!#?@$75!~B$!#?&~!#?&b!#>q>}!{=$Q!#>d~!#>dBQ!#=Z~!#=Z<|Q!#=R+Q!#=M%}O2Q!#=H$m!#=H&vfxQ1aQ4{Q1bQ4|O1Q4}O3!#}\+!$41%!$1l'!$s~%xQ1bQ6r!#~l'oO2S76O3Q1bQ74O1Q4zO3S77!$2>6!si&z!$#i2sO2O2S7!$ti+qO2S79O3S7:!sR&7!$to&S7;!sK&pO2S7<f1O4!$7i>Q77!$30/!$l/&!$kr$!$k9,Q77!$2P/!$k0&!$js$!$j;,!sO$!$j<3Q77!$j=9Q77!$j>8!$x4=z!vI&y!vI3r!vI%=O1Q7<O!$x,&7=!$x,&76O3fxfw!$w~%v!x8$4fuftfs!$~6$!x?07:Q7;!sp$!wv>}!tS3v!tS%>!wv+tO2S7?O3S7@!t`'>!wv+A!sK&sO2S7B!wvD!tB%{!tB3t!tB%C!tB+rO2S7D!uy,C!uy+!yO$!$SH0!$jo03^!$=M4!$jN&!$=M>Q7!$Rd0!$hH03c!$=14!$g|&f~O!$<l:!s{$!ye$w!ye0!%ys+v!ye2Efu!ye9!x-:~!vj3w!vj%F!vj+uO2S7G!vj,F!vj+?!wvJ|!t23u!t2%HO1Q7B!t$,H!t$+DO3S7!$G=0!vn'!$kx$!$k<,Q7!$Fc0!$k3&!$jv$!$j;,!sO$!$j<3Q7I!$j=9Q7I!$j>6!}P>~!|E$@Q7A!uN$f|f{!|z&zfvfuO4fyfxfw!%x75!vH%p!$e7$!vK1!&4]$7J!wW+wO2S7KO3S7L!vX'J!|_+M!sK&vO2S7N!wgIp+01@!tE3x!tE%OO1Q7N!wj,O!wj+GO3S7P!wj1!$jU/3o!|X6!$j1%!|XAP!x?1!$h%/3!%N/5!$gZ&!#Sp%!|[<P!xn&{!xn0P!xn+z!xn2Pfy!xn7!v[-7LQ7M!v?$S7Q!v&1!u+&!$io$!$i0,Q7!%ep0!$hy&!$ha$!$g{,!sO$!$gy3Q7Q!$gw9Q7Q!$gu4!zl=!#hR%!xo'B!xo3z!xo%R!z6+xO2S7S!xy,R!xy+KO3!zy$!y_&!{X$~fzfyO4f}f|f{!%BU+!t?,!&5l3{!t?%T!t?+yO2S7U!t?,T!t?+!tT$!w3/!$i'/3~!$N85!$g1%!z7@!tj+D!tj3|!tj%!%xP+zO2S7W!tj,!%xS'7UO3S7X!xQ0!$em043!{$5!$eC&p!$Y2$!{$<X!$Ia+@!y'0X!y'+~!y'2Xf}!y'5DQ!$g-$!$fG,!ut,E!ut3}!ut%Y!ut+{O2S7Z!ut,Y!ut+WO3S7[!ut1!$g%%!$fi$!$f',Q7[!$f%8Q7[!$K{-!$f#0Q7[!$e}2!{KAG!uP,F!uP3~!uP%\!uP+|!%:w,7\!uM+Z!{H%E!y3&i!$Nm%Cf~f}O4!|N$!{h,!{T$!$dc$!$_/,!tT,H!tT2!uu%!tW$]!tW+~O2S7^!tZ,]!tZ'!sE%}O2O3S7_!w01!$\%%!$_X$!$^o,Q7_!$^m8Q7_!$^k<Q7_p!$^i4!t%$Q!uM6I!uM6B!uM%!%wJ'!v>%2S7a!uP,!%wP'7^O3S7!%R00!$YJ&!$\y$!$\8,Q7b!$\68Q7b!$\4<Q7bp!$\22!yTAK!uW,J!uW6C!uW%c!uW/A!yZ/c!uT+a!yZ%I!xq&!yZ'G!sm$!w/&p+0!#g<$!z$%!y`%b!w36L!tZ6E!tZ%d!tZ/CO2S7e!t],d!y]0!tD%!y`$f!$Wy8K!$m39KO2!$\[C!&,h$7!%u;%7gp+01OO!#53<f!x?,H!x?0f!x?/G!x?2!u;$F!x?1!vM4M!vM6F!vM%h!v'/DO2S7i!vM,!%u='7eO3S7j!vC9L!vC:L!vCF!&-H$7!%s+%7kp+01!&-H<Q7j!vC,!&-L-Q7j!vC/!&-P0Q7j!vX%4!{ZIO!vW,N!vW6G!vW%l!vW/EO2S7m!vW,l!vW+i!{]%M!v/$!{],Kp!{b'F!{]%Jp!|'+!#>m6O!tW6!&+0$7n!tW/FO2S7o!tW,n!tW+mO3!x,9N!x,:O!x,F!&+4$7!%p}%7pp+01S!x,=!uE+P!uE6I!uE%q!uE/GO2S7r!uE,q!uE+oO3S7s!x|,L!x|0s!x|/K!x|2s!w6$!x|/!ur4P!urF!&+F$7!%oB%7tp+01T!urFQ!ur6J!ur%u!ur/HO2S7v!ur,!%nM'7rO3S7w!ur,!&,A-Q7w!ur/!&,E0Q7w!v/%4!{nGS!u&,R!u&6K!u&%x!u&/I!#8J-x!u#+v!{k%Q!vy$!{k,Op!{p'J!{k%Np!|9+!%]q2!tT$!w\F!%}J$7y!w\&yp+01W!w\FT!uX6M!uX%z!uX/KO2S7{!u[,z!#9H3J!#9H$|!wf,P!wf0|!wf/O!wf2|!u}$!wf,!u_=!&&>$7!%35%7}p+01X!u_FU!u_6N!u_%~!u=/LO2S80!u_,!%h6'7{O3S81!uU,!&'<-Q81!uU/!&'@0Q8!#6^$!uU%!z;AW!u$,V!u$6O!u$$8!w?0M!z;-8!%du'80!z;%Up!xT%!z;'!sm%!ut%!z;$Rp!za+!%`U;p+01!&#I$8!%dq%8!t'$Z!w?FX!u=6Q!u=%4!u=/OO2S85!u@,4!yx4N!yx$86!wI,T!wI06!wI/S!wI26!ub$!wI'!tt4Y!tt6R!tt%7!tR/PO2S88!tt,!%`z'85O3S89!tj,!&$v-Q89!tj/!&$z0Q89!u#%4!y3C[!t~,Z!t~6S!t~%:!t~/QO2S8;!t~,:!t~+8!y6%Yp!wj%!y6'Wp!y;'R!y6%Vp!y\+!%`U+!tW,[!tW6!&#F$8<!tW/RO2S8=!tW,<!tW+;O3!vT,W!vT/!t3+\!t36U!t3%>!t3/SO2S8?!t3,!#hA&Q8=O3S8@!wK/W!wK2@!uc$O4!y58]!tO6V!tO%A!tO/TO2S8!#cc+8A!tO+?O3S8C!tO/!&#50Q8C!td%4!xrA_!tc,^!tc6W!tc%D!tc/UO2S8E!tc,D!tc+B!xr%]!w&&!xr'[p!xw'V!xr%Zp!y@+!xr7_!tW6!%}s$8F!tW/VO2S8!#g{+8!#g{'8EO3!v9/Z!v91!t7+`!t76Y!t7%H!t7/WO2S8I!t7,!#h2'8G!uh%ZO4Q!%#h/!t2,a!t26Z!t2%J!t2/X!#6u-!#ea&Q8IO3S8!%$Z7!t1,c!t16!%{4$8L!t1/ZO2S8M!t4,L!#5i3YO2!#fl9S8!%aq$sQ1tQ8K!%=[8_O2O7S8OQ!#D94_O!%=^%8!#ug$!%=^9a!#8d$Q!#8d%Q!%%}68R!tX1!&?M2!z7,^p!z'+O4S8S!tm%T!tm2Q8!~F$UQ1LO3S8V!tn&!&0F3!s~,`!w$$p+01[O4!u$%W!u$&W!&+T5S8X!u$0!#J^7`!tk%Y!vZ6!&+a&S8ZQ!#@Y=!&+g$8!&XW%8!}+$!&+j3S8\!#9=,!%'{,]O5S8]!sB/!|P/\O5S8^!#3f/K!uv&S8_O2S8`O2S8aO2S8bO2S8cO2S8dO2S8eO2S8fO2S8gO2S8hO2S8iO2S8jO2!%'O$8NQ8j!%'O$8OQ8i!%'O$8PQ8h!%'O$8RQ8gfE!s1$TQ8f!we'UQ10Q6Y!$fV$o[S8kg0109S8l!u&$f1O2S8mg010VS8n!x'0O3O2S8o!u:$!wK-f1O3n010!s#$20000S8p!t=$!#4Q0d!}%6!&zD$8!#N8/[!~4/!#N5'!};%!sd,f!#E}$22f0O5i2c1zpB012cg011n!uA+g012PS8r!y5%!s='3Q8mO2Q!ui%]!$]3$YQ!sL/^f3O3!u73g!u76!&&0$8s!u7/^O2S8t!u:,s!#3:3]!#A}$u!uG0!$ZG$8vQ2!t]$10Q8kf1Q!wK+d!t>%3S8wO!yw$_!wK,df5O3S8x!wN1O5f1!uJ,_f4O3S8yg0133S8!x-+!y0&!uc2i!uc6b!tp%{!uA/!{&$|!uc,!&8B$S8}!sK/!{T$~O3S9!'5?01!x2&!uf+Q6Z!ug,!sa$bO3S91!ug%a!ug,f!z45O5i2d2H!''v$d!x|$2!~Q+!ty&!$ZT%`!$Kf%g013O!xj$!tB'e!t6$O3S92Q6Zg013kS93!$6[$1!'&@$M!sW+f1f0O3Q6ZO!#5N+f!&1l$f1!#4:$!ze%O2S94!#3Y$!sO$!'''&!sH$!u{$O2!t#02!zd$6ZO!%/I&95Q94!sI03f2!sI0g015@!tc+f0n20!v='1!v>$00!%&R$!$>D$0Q!uM-95!#5@$!s+$0f!wD-!$>j0:p!#<%$^O2S96!vx,c!%%H0!vg$!%%C697!$?P0D!t7$!sv&8!sv,f!%-N0p+01h!sv89!$@6<!tz$j!t&&:!t&,j!tz5l!t&8;Q9:Q9;!%+<$p+01m!ss&<!s-&=!sk&9<!%+?3p+01o!sM&>!t+8?!$AnI!$gn90!%%T&bQ!%&c%!%'+$!'0H$>O1S9@O1O2S9A!sG%g016]!s-%7F!s-&g!$y`%!%'E&=O2S9BO3Q5aO3O3Q5eO2S9C!t9&!s/]!%'@8!$D'+!%&H4!%'3%7Q5nO4f2!%&;,!%&w<7O2f7!%&t,9Df4!s_-3Q5lO4O4!$E?e!$^6YEQ6JQ!$^''O!%#0[~Q6LO!%#n}!$tQ+9EQ6O!t9E!$`}Ag018ES9F!ur,!u2D!${QV!%$/-KO2S9GQ6?O3S9H!$}s+3;O2S9I!$}sM9IQ6BO3S9JQ5{Q9G!$|'+9K!u=w!t6%!u=&!&5X%2S9L!u%OLQ6FO3S9M!u%$I!z/M!t~W!v|$!tnJ!t`&G!{id!$|VD!um+S9NQ6R!t9~!uF,S9O!$}i:=O6!tQ~!wF-!tN:>!tN0!t7:9E!#4pG!%3]&!$PN6!$PRbi2e4__x!%MF$e!$P`@i2f4__p!$}Y$f!#;~J6]Q5<Q1W!#<}0PQ1Df8!#C?%LO!#ix&kf:!s0%6_f<!#C&$10f5!&^e$!${g'8!${g$9Qf9O!${g&9!$|l$8!sq$!sP+:!s<+!sa+3<O2!${-$!sM/29O2!st1!sM,1!$|3&<O2S9R!'BR$DQ9RfD!s0+FO!#Fz+f;!#Ei$;!'F>$!uo/!s+\!$SLHe!s+$!$SR;!s+$f!$|P324!$rv$9S!s6&3!$|S$9T!#CL'!'M'$`!sC&^O2S9U!s3$!#`3$,!%K]$!#Ue'28O2!s\$f<fCp+01kp+01mp+01N!$l&HH!{%$Si2g!$z;%!${C$g!$TZ,!$Tx$!$UJei2h!t3&!$|`$!$~8$gO!${g$CO!#I~&6ZQ92O3Q8z!s4&6Y!#O+2j!#O+5c!#KV$V!#N_-a!#Sz,9!$;Y'8|O3Q9V!#N_1f0!#NL$b!#NL+g!s~%!#NO5i1b!}U$ig01!#Sv$iQ8{p!#VR&_!tK$!#K'/96Q!#JE198Q!#I_=!#Hs$!s+&=Q!#H#KQ!#GyBg01:NS9W!s1%;7!sK$SO2S9XQ5dO3!#HG3e!#=A$YQ5aO3S9Z!#Gh'[!#G2&!s/\!#Gh+S9\!%L,/9]!$dsp!#FZ99Q66O7S9^!#F3]:O7S9_!sgD!$eY~!$eY~!$eY;!#G|%!%;e6S9`O!$eN~!$eNJ!#8y'2O2f7!#92%Gf9O2S9a!$ef9FQ!%6VJS9b!#9;]!#95;S9c!#92-9TQ9SQ!#8V3+024!$}@%!#8I%!$}CH!wF$!$fd$!#84w!s+$!#8%%!#5WN!%^~$IQ19O1S9dO2S9e!%b#+9!'8r%1F!&Xc%!sH%f!wo'S9g!s/'h!%_A/9d!%_A39i!%b//!sk,!wE$DS9j!#Yn;!#YH$S9k!#Yn+l!#Yn4n!#Xh7lQ9kQ9lQ5:Q!#Y2%!tO'>!#Y^621!sJ&!sq4!#8W-f9!%]g$9mQ9gf>!s3&nQ5@fB!s3&o!#8rUQ9W!s+$X!#8U%9@O2O3Q!#8J,p!#7l&p!#7l0q!#7]~!#7]'6Q6xO7S9r!sgC!#7>g!tS:K!#LGW!%Tj%!#4P$1Q12Q3>O1O3S9s!#LZ'L!#T7$t!th[N!thY@Q5{Q!tU-O!tU%u!tU[Q!tUYG!tU2R!tU%v!#:4H!%9%+VO3S9w!w41:O3S9x!#:P1S9y!#:L~!#:LMf7Q1Hf2!#Ni&!#:B$!#M-'7O2S9z!#:s%6cQ3@O2!'l&%9{Q1DQ!sC,f!sC%>!sC%|!sj,6!#MW+Nf6Q3<O2!sQ%!'a-$9}!sA%!s%%f7Q!$BW$VO2S9~Q1SO2!#6-0!s+G!#;Ub:0f0Q3CQ3KQ3Z!#MQ%6!&T^%!#MN&7!#MN'6Q1^!#M+$6!#;s/7p,1Sf?fFp+01n!#;s'!#;e1B!x_$Si2j!#Kq%!%I,$j!#:t,U!#;L,!#;vqi2k!tE&!%Kj$k!s+$jp+01Xp+01WO9!#Lx%90Q8{!#sh26Z!#sV4p!#sr$!#L02eQ91f0O!#NG$C!zb$df5f0f4O7i2l2e!#;s$lf0O1Q1oQ8yO1f}f5f4O2!tQ%p+01gQ!#w}$8xO5g01;`S:1!#Nf$p!#oA$!#Nc3a!y|$:2O1Q8~!#{@16!sB%3Q22!u7,ef6O3S:4Q1NQ:!$?%$S:5Q8tQ!t9$!t6%!sZ%:4Q:2Q8~f0!#r<5b!#=P$:!#r<,b!#=P4d!#=P6:!#r<6!#rf$S:!#r<,e!#r<4g!sv8!#r<Bi!t&&!#r<,i!tz5k!t&8;Q::Q:!#r<,!#@A%:!#r<%:!#r<&:!#r<8!#@J$S:!#r<7:!#Q;]!#O7-!#oJ33O2f2!s8'o!#oF-S:@!#p+4!#pU%6Q5l!%s^3:A!#?]B!s=;!#LZD!#i5$6t!%pp'S:B!#;cC!%qzU1x!%qz,S:CO8S:!#@5C!#Qz[:B!#Qz$:E!sg+!#N}~!#N}$Q!#LS0!#7|$2!#^O$:FQ1HfH!%\>%`!s@&!zU$G!s3$!#8#'fH!#Lq%Gp+01j!#Lq~!#LqZ!||&3O2eS:H!#4H/:6Q!#3b1:8Q!~|+9eQ9hQ9iQ!#KV=!~b%S:I!#30+k!#304m!~&8JQ:IQ:JQ5:Q!~L&S:K!t}'!#KY80!sM$!st8L!~x09mQ9gQ9nQ5@Q!#KGI!#JX,!}yE!{tF!#J9C!{U/!#D-~!{U%!#@S65!{U&M!w-%fK!{U+5!wV&N!s3$!{U,K!#@S%J!xE$!#@SA!s+$!#@H~!#@H,!s+$!#@=%!#Dp%:3Q6s!+4\$:OO2S:PQ9f!{l$Q!{lN!{`5!#:~$!s+&=Q:!#dGk!#RS+9B!#RK/:R!sP&!s/]!&0s9:S!#;[8mf2Q!#;?&!#;P+T!#:xZ!&-4+!#9B$U!#8xC!%U`N!#`z~!#`zM!%Rf$!#_yx!#:I4!%`Y$Q:FQ!#:22!sD$!#:5$!#:3$+01l!%^HJ:!}6%!#:;~!#:;52!%S888{!%S,'S:W!#O_%!%S03!#:d^!#9x$!s+&KQ!#9<e\!#9<+!|=D!{nh!%SBe!#[/D!#YzD!#XmKzQ5{Q!#XQ3!}x~!}xQ|Q6bQ9{Q9|Q!#W2'9!$i`$S:X!#V{~!#V{7!#=K/!#Vk&6O2Q:MQ!#=42!#Vr%1Sf?p!#|u&o!#=:;S:!~'%!#==~!#==G2Q7!~?$Z!#=5$!%SL%8~O2S:[!%SO$p!$Kr%:\O6!#3-/!$'`&Q1TQ!#={$]Q8{!#Z7$:WQ!$v|&!#3:Q!#>2K!yiB!#=x+_Q9Y!$DB,aQ9A!#=s'^O2S:_!#=B&!s/a5_Q5aQ!sy%`!s:'!#?E'B!#|I/2<!$E8+;O2O!$E0':a!s}'`!s/4!sA>`!#?L:!#?\4b!#?\8!#S]%!#T7&9D!$Df-!#T4;4!$Ec$!$Dv&S:c!#I4cg01=!#g`U9LQ9F!$7-,6S:d!#I|M!#6X:!$@^}!&?HO!$@@,S:e!tcxH!tcU!$D$,:f!tcD!$<O9NQ6LO7S:g!sg[OQ6OO7S:h!sgD!$$k+!v@X!#mf$!&>:%Q!&>5$6VQ9L!|h%i!vYI!sf$:i!%hK$:j!$%~0!%hMv!$>q<!#6AC9P!$=u%3f2O3g01=X!#UK&!&9o$kf9O2S:l!$=>+6!$=>$7!#8W$6c!#fY&m!$>Z-3VO2!&;p&6d!$>P$S:n!sI&9Q!&;\&6g!sB'o!#o,+:O2S:pf>O2S:qQ1DQ:pf@O2S:rQ6!tW,Q6n!$4I$:sQ!&;E-;!sv%t!#mX%NQ:t!#?H%uQ6nO!$>K^!$>?a!&;]4o!#oP$9>!#?5%!#?S,0fEp,1Sf9f@p+01g!#K'Kv!yT$!#?`$!#Jqr!wB%:PQ:2!#>F%ZQ:3O2O2eQ:[Q:\O6O=Q:HQ!#U]~!#U]P!#T4,!#JS~!#JS,!&%}~!&%}~!&%}]!$8<%!&%}~!&%}z1F!&%}~!&%}D!#Uk~!#Uk<5!#Uk9}!#Uk,w!#Uk~!#Uk~!#Uk~!#Uk~!#Ukx!&%5$!#Uk~!#Ukt:XQ1Y!$,e~!$,e9Q!#Tf~!#TfN5!#Tf%x!#Tf0tO2S:y!#Tf+^O2S:z!#Tf7:]Q8}!#=;%w!#T[~!#T[I!#QN,!#PSeQ!#Oc~!#Oc+!#NHD!#M,D!#LfD!#LG~!#LG,:j!#L-NjQ61O3!#L'~!#L'f:kQ:lQ:mQ:nQ:oQ:qQ!#JC-:sQ:u!#I~+!%TA$!#I{~!#I{EQ!#Ho~!#Ho,!#Mw%:x!#Ho+yQ:zO6O=i2m1C!sW$m!%7'&uQ!%0R0g01>5Q!%0C+!%044ei2n3Hn!x,%nf0O1i2o1ri2p1en10212i12o01021112p1112b!tB$i!s+$oQ8Wg01>U!%6+/f!%JN$O5S:{O!$iZ$!%-S&8TeQ4^Q8VQ8!#@H$!%:W,^O!,>5$MQ10f0Q1LO!&hG$cfsQ8Ug01@1!sP'p!%=@,O6!sx$XQ8dQ!%88-!%70$!%-2-[!#6<'cQ8oQ6Y!vG$!%;`&!vS$!%+o$!%<W,bf3!%823:!+Ad%:|!sz&!s\%Tfrf2f1O2n0112i!sU'!vM%Q8WQ!v+44^Q8YQ8cfA!s1$ZQ8bf=!s1$\Q8af9!s1$]Q8`f5!s1$^Q8_f1f0!'?H6!s$%!%I5@b!%<v%!$cG$Q8!%:#$p!%@,+=ei2q3Fs!w?%qi2r3Cb!s3%r!tG$2n211!v'$1012!v4&!sF$Ci2s3Cn!sS%s!sSEt3Bc!sS%t!sS'0!sS<u3L!sS&u!sSEv3C!sS&v!tUEw3Bw!sS%w!sSEx3L!sS&x!tUEy3C!sS&y!t$Ez3GR!sS%z!sSE{3AG!sS%{!sS=i2|2X!&in$|i2}2X!zG%}i2~2F!'E'$~i302CbpB0130!uG+0!tE:312Cn!sR$1!sRE22Bc!sR$2!vGD332L!sR%3!sRE42C!sR%4!sRE52Bt!sR$5!vqD362L!sR%6!s~E72C!sR%7!s~E82Bw!sR$8!sRE92L!sR%9!tRE:2C!sR%:!sRE;2GR!sR$;!tRE<2AG!sR$<!s~=i3=3Hhi!sM$=i3>3Hlo!s3$>i3?2He!s2$?f4!$KC$012:i3@2Hj!s>$@i3A3HSV!s3$A!tE%!s+$0i3B2xh!s>$Bi3C2xl!s2$!sD%pi3D1!sh%Di3E2!sg&Ei3F2b!wT%Fi3G3nx!s3%Gi3H2t!{A%Hi3I2wk!s2$Ii3J3cn!sK%Ji3K1m!s1$Ki3L2CB!s2$Lo").
Qed.

(** count[k]'s u16 store, its address and bytes up to equality *)
Lemma ITM_cnt_store' : forall CB m cnt wk tb nxt bt SV k v a bs,
  ITMEM M0 S pb F s1 CB m cnt wk tb nxt bt SV -> 0 <= k < 16 -> 0 <= v < CB -> SVin SV ->
  a = F + 32 + 2 * k -> bs = Z_to_le_bytes 2 v ->
  ITMEM M0 S pb F s1 CB (wbytes m (zw a) bs) (arr_set cnt k v) wk tb nxt bt SV.
Proof. intros CB m cnt wk tb nxt bt SV k v a bs H Hk Hv HSV -> ->. apply (ITM_cnt_store B); assumption. Qed.

(** the static tables' range misses ITW; then the memory leaves it unmapped *)
Lemma ITM_rod : forall CB m cnt wk tb nxt bt SV, rod6a_clear M0 ->
  (forall x, ROD6a_LO <= x < ROD6a_HI -> ~ in_franges (ITW S pb F s1) x) ->
  ITMEM M0 S pb F s1 CB m cnt wk tb nxt bt SV -> rod6a_clear m.
Proof.
  intros CB m cnt wk tb nxt bt SV H0 Hw H x Hx. rewrite (proj1 H x (Hw (bv_unsigned x) Hx)). apply H0. exact Hx.
Qed.
End Walk.

(** the fourteen slots of the both main loop *)
Lemma SVM_cells : forall s1 m S F root ty used low curr sym, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.fcells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs s1 m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF.It6a_7.SVM S F root ty used low curr sym) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (s1 + 16) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF.It6a_7.EXA S ty) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (s1 + 24) 8 ((S + 160) / 2 ^ 3 + 2147450880)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (s1 + 32) 8 (2 ^ root - 1) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (s1 + 40) 8 used
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (s1 + 48) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF.It6a_7.BSA S ty) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (s1 + 56) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF.It6a_7.tflA ty)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (s1 + 72) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.it_match ty) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (s1 + 80) 8 (2 ^ 64 - 1 - (S + 808))
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (s1 + 88) 8 low /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (s1 + 96) 8 curr /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (s1 + 104) 8 sym
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (s1 + 112) 8 (2 ^ 64 - 1 - (F + 32)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (s1 + 120) 8 (S + 160)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (s1 + 144) 8 F.
Proof.
  intros s1 m S F root ty used low curr sym H. unfold SVM, fcells in H.
  repeat match type of H with Forall _ (_ :: _) => let C := fresh "C" in apply Forall_cons_iff in H as [C H]; cbv beta iota in C end.
  repeat split; assumption.
Qed.

(** inftrees.c's static tables in the ROM *)
Definition tab16_byte (f : Z -> Z) (j : Z) : byte := Z_to_bv 8 (Z.shiftr (f (j / 2)) (8 * (j mod 2))).

Lemma rom_u16_cells : forall A f (n : nat) mem,
  chk_rom s6a_segs A (tab16_byte f) (2 * n) = true ->
  (forall x : word, A <= bv_unsigned x < A + 2 * Z.of_nat n -> mem x = None) ->
  0 <= A -> A + 2 * Z.of_nat n < 2 ^ 64 ->
  cells s6a_segs mem A 2 2 (Z.of_nat n) f.
Proof.
  intros A f n mem Hchk Hnone HA HAn i Hi. unfold cell.
  assert (R : forall k, 0 <= k < 2 -> seg_rom s6a_segs (zw (A + 2 * i + k)) = Some (Z_to_bv 8 (Z.shiftr (f i) (8 * k)))).
  { intros k Hk. replace (A + 2 * i + k) with (A + (2 * i + k)) by lia.
    unfold zw. rewrite (chk_rom_sound s6a_segs A (tab16_byte f) (2 * n) (2 * i + k) Hchk) by lia.
    unfold tab16_byte. f_equal. f_equal.
    replace ((2 * i + k) / 2) with i by (rewrite Z.mul_comm, Z.div_add_l by lia; rewrite Z.div_small by lia; lia).
    replace ((2 * i + k) mod 2) with k by (rewrite Z.add_comm, Z.mul_comm, Z.mod_add, Z.mod_small by lia; lia).
    reflexivity. }
  assert (N : forall k, 0 <= k < 2 -> mem (zw (A + 2 * i + k)) = None).
  { intros k Hk. apply Hnone. rewrite u_zw_small; lia. }
  assert (E1 : forall k, (zw (A + 2 * i + k) + 1)%bv = zw (A + 2 * i + (k + 1))).
  { intros k. rewrite word1_nat. replace (A + 2 * i + (k + 1)) with (A + 2 * i + k + Z.of_nat 1) by lia.
    rewrite zw_add_nat. reflexivity. }
  replace (zw (A + 2 * i)) with (zw (A + 2 * i + 0)) by (f_equal; lia).
  cbn [rdn Z_to_le_bytes].
  rewrite (N 0), (R 0) by lia. rewrite (E1 0). rewrite (N (0 + 1)), (R (0 + 1)) by lia.
  cbn [Z.add Z.mul Pos.add Pos.mul]. rewrite Z.shiftr_0_r. reflexivity.
Qed.

Lemma lbase6a_chk : chk_rom s6a_segs LBASE_A (tab16_byte (arr_get lbase_a)) (2 * 31) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma lext6a_chk : chk_rom s6a_segs LEXT_A (tab16_byte (arr_get lext_a)) (2 * 31) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma dbase6a_chk : chk_rom s6a_segs DBASE_A (tab16_byte (arr_get dbase_a)) (2 * 32) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma dext6a_chk : chk_rom s6a_segs DEXT_A (tab16_byte (arr_get dext_a)) (2 * 32) = true.
Proof. vm_compute. reflexivity. Qed.

Local Ltac rod_rng HM := intros x Hx; apply HM; unfold LBASE_A, LEXT_A, DBASE_A, DEXT_A, ROD6a_LO, ROD6a_HI in *; lia.
Lemma lbase6a_cells : forall mem, rod6a_clear mem -> cells s6a_segs mem LBASE_A 2 2 31 (arr_get lbase_a).
Proof.
  intros mem HM. apply (rom_u16_cells LBASE_A (arr_get lbase_a) 31 mem lbase6a_chk); [rod_rng HM | unfold LBASE_A; lia | unfold LBASE_A; lia].
Qed.
Lemma lext6a_cells : forall mem, rod6a_clear mem -> cells s6a_segs mem LEXT_A 2 2 31 (arr_get lext_a).
Proof.
  intros mem HM. apply (rom_u16_cells LEXT_A (arr_get lext_a) 31 mem lext6a_chk); [rod_rng HM | unfold LEXT_A; lia | unfold LEXT_A; lia].
Qed.
Lemma dbase6a_cells : forall mem, rod6a_clear mem -> cells s6a_segs mem DBASE_A 2 2 32 (arr_get dbase_a).
Proof.
  intros mem HM. apply (rom_u16_cells DBASE_A (arr_get dbase_a) 32 mem dbase6a_chk); [rod_rng HM | unfold DBASE_A; lia | unfold DBASE_A; lia].
Qed.
Lemma dext6a_cells : forall mem, rod6a_clear mem -> cells s6a_segs mem DEXT_A 2 2 32 (arr_get dext_a).
Proof.
  intros mem HM. apply (rom_u16_cells DEXT_A (arr_get dext_a) 32 mem dext6a_chk); [rod_rng HM | unfold DEXT_A; lia | unfold DEXT_A; lia].
Qed.
End FXG.
