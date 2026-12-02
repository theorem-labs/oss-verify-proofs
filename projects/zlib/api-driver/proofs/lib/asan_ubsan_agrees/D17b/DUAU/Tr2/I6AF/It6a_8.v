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
  intros CB m cnt wk tb nxt bt SV j e xl xh a H HSV Hj -> He Hlo Hhi.
  destruct H as (AG & GR & Cw & Lw & Bw & Ct & Lt & Bt & Cc & Lc & Bc & Cn & Cb & Fs).
  assert (X0 : ITMx CB m cnt wk nxt bt SV) by (unfold ITMx; tauto).
  assert (X2 : ITMx CB (wbytes (wbytes m (zw (S + 1384 + 4 * j)) (Z_to_le_bytes 2 xl))
                               (zw (S + 1384 + 4 * j + 2)) (Z_to_le_bytes 2 xh)) cnt wk nxt bt SV).
  { apply ITMx_w; [apply ITMx_w; [exact X0 | ..] | ..]; rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat]; first [exact HSV | lia]. }
  destruct X2 as (AG3 & GR3 & Cw3 & Lw3 & Bw3 & Cc3 & Lc3 & Bc3 & Cn3 & Cb3 & Fs3).
  unfold ITMEM. split; [exact AG3|]. split; [exact GR3|]. split; [exact Cw3|]. split; [exact Lw3|]. split; [exact Bw3|].
  split.
  { intros i Hi. rewrite arr_get_set. destruct (Z.eqb_spec j i) as [<-|Hne].
    - replace (arr_inb tb j) with true by (symmetry; apply arr_inb_spec; lia). cbn [andb].
      apply cell_pack2; [lia | lia | exact Hlo | exact Hhi].
    - cbn [andb].
      pose proof (Ct i Hi) as C.
      apply cell_write_other; [apply cell_write_other; [exact C | ..] | ..];
        rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat]; lia. }
  split; [rewrite arr_len_set; exact Lt|].
  split; [intros i Hi; rewrite arr_get_set; destruct (_ && _); [exact He | apply Bt; exact Hi]|].
  split; [exact Cc3|]. split; [exact Lc3|]. split; [exact Bc3|]. split; [exact Cn3|]. split; [exact Cb3|]. exact Fs3.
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
