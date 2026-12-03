(*            (shared C5               , rules                ):                                ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths and short qualifiers only. Image values: see the RETARGET notes below (none yet = the 11-15
   values). *)
(*         (ASan trees.c,           ): the trees.c tables and the three static descriptors on the dsl ASan image, the
   ASan layout D6A/TreesRod6a leaves to the trees side. The tables are E1/TreesRod's (   's addresses, one window
   <11-15 addr> .. <11-15 addr> with their redzones); the descriptors lie at stride 64 (static_l_desc <11-15 addr>, static_d_desc
   <11-15 addr>, static_bl_desc <11-15 addr>: 32 bytes each, then a 32-byte redzone), not in U's 96-byte block, so TreesRod's
   trod_ok / sdesc_cells do not hold and are restated here: trodA_ok (the bytes, by vm_compute), trees_rod_clearA (the
   memory leaves both windows to the image), and TreesRod's read and cell lemmas over them. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec SeqExec StoreOk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 MemRel RomRead TreesRod.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState TreesTab TreeModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRod6a.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Definition SDL_A : Z := AddrAU.d_static_l_desc.
Definition SDD_A : Z := AddrAU.d_static_d_desc.
Definition SDB_A : Z := AddrAU.d_static_bl_desc.

(* a descriptor's address on ASan *)
Definition SDAa (t : tree_id) : Z := match t with TL => SDL_A | TD => SDD_A | TB => SDB_A end.

(* one descriptor's 32 bytes as 8-byte and as 4-byte words: static_tree, extra_bits, extra_base, elems, max_length *)
Definition sdA_w64 (t : tree_id) (j : Z) : Z :=
  match j with
  | 0 => STP R6a t | 1 => EXP R6a t
  | 2 => sd_extra_base t + sd_elems t * 2 ^ 32 | 3 => sd_max_length t
  | _ => 0
  end.
Definition sdA_w32 (t : tree_id) (j : Z) : Z :=
  match j with
  | 0 => STP R6a t mod 2 ^ 32 | 1 => STP R6a t / 2 ^ 32
  | 2 => EXP R6a t mod 2 ^ 32 | 3 => EXP R6a t / 2 ^ 32
  | 4 => sd_extra_base t | 5 => sd_elems t | 6 => sd_max_length t
  | _ => 0
  end.

(* the memory leaves the tables' window and the descriptors' 160 bytes to the image *)
Definition trees_rod_clearA (mem : word -> option byte) : Prop :=
  rom_clear mem (tr_lo R6a) (tr_hi R6a) /\ rom_clear mem SDL_A (SDL_A + 160).

(* the ten tables as TreesRod's trod_ok checks them, the three descriptors, the bounds *)
Definition trodA_ok (segs : list Segment) : Prop :=
  chk_rom segs (tr_length_code R6a) (tab8_byte (arr_get length_code_a)) 256 = true
  /\ chk_rom segs (tr_dist_code R6a) (tab8_byte (arr_get dist_code_a)) 512 = true
  /\ chk_rom segs (tr_bl_order R6a) (tab8_byte (arr_get bl_order_a)) 19 = true
  /\ chk_rom segs (tr_extra_lbits R6a) (tab32_byte (arr_get extra_lbits_a)) (4 * 29) = true
  /\ chk_rom segs (tr_base_length R6a) (tab32_byte (arr_get base_length_a)) (4 * 29) = true
  /\ chk_rom segs (tr_extra_dbits R6a) (tab32_byte (arr_get extra_dbits_a)) (4 * 30) = true
  /\ chk_rom segs (tr_base_dist R6a) (tab32_byte (arr_get base_dist_a)) (4 * 30) = true
  /\ chk_rom segs (tr_extra_blbits R6a) (tab32_byte (arr_get extra_blbits_a)) (4 * 19) = true
  /\ chk_rom segs (tr_static_ltree R6a) (ct_byte (arr_get static_ltree_fc) (arr_get static_ltree_dl)) (4 * 288) = true
  /\ chk_rom segs (tr_static_dtree R6a) (ct_byte (arr_get static_dtree_fc) (arr_get static_dtree_dl)) (4 * 30) = true
  /\ chk_rom segs SDL_A (tab64_byte (sdA_w64 TL)) 32 = true
  /\ chk_rom segs SDL_A (tab32_byte (sdA_w32 TL)) 32 = true
  /\ chk_rom segs SDD_A (tab64_byte (sdA_w64 TD)) 32 = true
  /\ chk_rom segs SDD_A (tab32_byte (sdA_w32 TD)) 32 = true
  /\ chk_rom segs SDB_A (tab64_byte (sdA_w64 TB)) 32 = true
  /\ chk_rom segs SDB_A (tab32_byte (sdA_w32 TB)) 32 = true
  /\ (tr_lo R6a <= tr_length_code R6a /\ tr_length_code R6a + 256 <= tr_hi R6a)
  /\ (tr_lo R6a <= tr_dist_code R6a /\ tr_dist_code R6a + 512 <= tr_hi R6a)
  /\ (tr_lo R6a <= tr_bl_order R6a /\ tr_bl_order R6a + 19 <= tr_hi R6a)
  /\ (tr_lo R6a <= tr_extra_lbits R6a /\ tr_extra_lbits R6a + 116 <= tr_hi R6a)
  /\ (tr_lo R6a <= tr_base_length R6a /\ tr_base_length R6a + 116 <= tr_hi R6a)
  /\ (tr_lo R6a <= tr_extra_dbits R6a /\ tr_extra_dbits R6a + 120 <= tr_hi R6a)
  /\ (tr_lo R6a <= tr_base_dist R6a /\ tr_base_dist R6a + 120 <= tr_hi R6a)
  /\ (tr_lo R6a <= tr_extra_blbits R6a /\ tr_extra_blbits R6a + 76 <= tr_hi R6a)
  /\ (tr_lo R6a <= tr_static_ltree R6a /\ tr_static_ltree R6a + 1152 <= tr_hi R6a)
  /\ (tr_lo R6a <= tr_static_dtree R6a /\ tr_static_dtree R6a + 120 <= tr_hi R6a)
  /\ (0 <= tr_lo R6a /\ tr_hi R6a < 2 ^ 32) /\ (0 <= SDL_A /\ SDL_A + 160 < 2 ^ 32)
  /\ SDD_A = SDL_A + 64 /\ SDB_A = SDL_A + 128.

Lemma trodA_ok6a : trodA_ok s6a_segs.
Proof.
  unfold trodA_ok.
  repeat match goal with |- _ /\ _ => split end;
    try (vm_compute; reflexivity); unfold SDL_A, SDD_A, SDB_A; cbn; lia.
Qed.

Lemma trees_rod_clearA_6a : forall mem, trees_rod_clearA mem -> trees_rod_clear6a mem.
Proof.
  intros mem [H1 H2]. split; [exact H1|].
  intros x Hx. apply H2. unfold SDL_A. cbn [tr_sdesc R6a] in Hx. lia.
Qed.

Lemma trees_rod_clearA_wbytes : forall mem (b : Z) bs,
  trees_rod_clearA mem ->
  (forall x : word, b <= bv_unsigned x < b + Z.of_nat (length bs) -> mem x <> None) ->
  0 <= b -> b + Z.of_nat (length bs) <= 2 ^ 64 ->
  trees_rod_clearA (wbytes mem (zw b) bs).
Proof. intros mem b bs [H1 H2] Hm Hb0 Hb1. split; apply rom_clear_wbytes; assumption. Qed.

Lemma trees_rod_clearA_agree : forall F mem m,
  trees_rod_clearA mem -> agree_out F mem m ->
  (forall x : word, in_franges F (bv_unsigned x) -> mem x <> None) ->
  trees_rod_clearA m.
Proof. intros F mem m [H1 H2] Hag HF. split; eapply rom_clear_agree; eassumption. Qed.

Lemma trees_rod_clearA_wr : forall m M, trees_rod_clearA m -> wr_ok m M -> trees_rod_clearA M.
Proof. intros m M [H1 H2] HW. split; eapply rom_clear_wr; eassumption. Qed.

(* a mapped range misses both windows *)
Lemma mapped_rodA_apart : forall segs m lo n,
  trodA_ok segs -> trees_rod_clearA m ->
  (forall x : word, lo <= bv_unsigned x < lo + n -> m x <> None) ->
  0 <= lo -> lo + n <= 2 ^ 64 ->
  (lo + n <= tr_lo R6a \/ tr_hi R6a <= lo \/ n <= 0)
  /\ (lo + n <= SDL_A \/ SDL_A + 160 <= lo \/ n <= 0).
Proof.
  intros segs m lo n HOK [H1 H2] Hm Hlo Hhi.
  do 16 (apply proj2 in HOK).
  destruct HOK as (L1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & B1 & B2 & _).
  split.
  - destruct (mapped_clear_apart m lo n (tr_lo R6a) (tr_hi R6a) H1 Hm Hlo Hhi ltac:(lia) ltac:(lia)); lia.
  - destruct (mapped_clear_apart m lo n SDL_A (SDL_A + 160) H2 Hm Hlo Hhi ltac:(lia) ltac:(lia)); lia.
Qed.

Section Reads.
Variable segs : list Segment.
Variable m : word -> option byte.
Hypothesis HOK : trodA_ok segs.
Hypothesis HRC : trees_rod_clearA m.

Local Tactic Notation "getchk" int_or_var(n) :=
  let H := fresh "CHK" in
  pose proof HOK as H;
  do n (apply proj2 in H); apply proj1 in H.

Local Ltac bounds :=
  let H := fresh "BND" in
  pose proof HOK as H; do 16 (apply proj2 in H).

Local Ltac clear_tab := intros x Hx; apply (proj1 HRC); lia.
Local Ltac clear_sd := intros x Hx; apply (proj2 HRC); lia.

Local Tactic Notation "rd1" integer(n) constr(BND) constr(A) constr(f) constr(N) :=
  intros i a v Hi -> ->; getchk n; bounds;
  eapply (cell_read_at segs m _ 1%nat);
  [ apply (tab_cell1 segs m A f N); [assumption | clear_tab | lia | lia | lia]
  | pose proof (BND i); rewrite Z.mod_small; [reflexivity | change (2 ^ (8 * Z.of_nat 1)) with 256; lia] ].

Lemma length_code_readA : forall i a v, 0 <= i < 256 -> a = tr_length_code R6a + i -> v = arr_get length_code_a i ->
  exists bs, rdn segs m (zw a) 1 = Some bs /\ bytes_le_to_Z bs = v.
Proof. rd1 0 length_code_bound (tr_length_code R6a) (arr_get length_code_a) 256%nat. Qed.
Lemma dist_code_readA : forall i a v, 0 <= i < 512 -> a = tr_dist_code R6a + i -> v = arr_get dist_code_a i ->
  exists bs, rdn segs m (zw a) 1 = Some bs /\ bytes_le_to_Z bs = v.
Proof. rd1 1 dist_code_bound (tr_dist_code R6a) (arr_get dist_code_a) 512%nat. Qed.

Lemma length_code_cellsA : cells segs m (tr_length_code R6a) 1 1 256 (arr_get length_code_a).
Proof.
  getchk 0. bounds. intros i Hi. replace (tr_length_code R6a + 1 * i) with (tr_length_code R6a + i) by lia.
  apply (tab_cell1 segs m _ _ 256%nat); [assumption | clear_tab | lia | lia | lia].
Qed.
Lemma dist_code_cellsA : cells segs m (tr_dist_code R6a) 1 1 512 (arr_get dist_code_a).
Proof.
  getchk 1. bounds. intros i Hi. replace (tr_dist_code R6a + 1 * i) with (tr_dist_code R6a + i) by lia.
  apply (tab_cell1 segs m _ _ 512%nat); [assumption | clear_tab | lia | lia | lia].
Qed.
Lemma bl_order_cellsA : cells segs m (tr_bl_order R6a) 1 1 19 (arr_get bl_order_a).
Proof.
  getchk 2. bounds. intros i Hi. replace (tr_bl_order R6a + 1 * i) with (tr_bl_order R6a + i) by lia.
  apply (tab_cell1 segs m _ _ 19%nat); [assumption | clear_tab | lia | lia | lia].
Qed.

Local Tactic Notation "rd4" integer(n) constr(BND) constr(A) constr(f) constr(N) :=
  intros i a v Hi -> ->; getchk n; bounds;
  eapply (cell_read_at segs m _ 4%nat);
  [ apply (tab_cell4 segs m A f N); [assumption | clear_tab | lia | lia | lia]
  | pose proof (BND i); rewrite Z.mod_small; [reflexivity | change (2 ^ (8 * Z.of_nat 4)) with 4294967296; lia] ].

Lemma extra_lbits_readA : forall i a v, 0 <= i < 29 -> a = tr_extra_lbits R6a + 4 * i -> v = arr_get extra_lbits_a i ->
  exists bs, rdn segs m (zw a) 4 = Some bs /\ bytes_le_to_Z bs = v.
Proof. rd4 3 extra_lbits_bound (tr_extra_lbits R6a) (arr_get extra_lbits_a) 29%nat. Qed.
Lemma extra_dbits_readA : forall i a v, 0 <= i < 30 -> a = tr_extra_dbits R6a + 4 * i -> v = arr_get extra_dbits_a i ->
  exists bs, rdn segs m (zw a) 4 = Some bs /\ bytes_le_to_Z bs = v.
Proof. rd4 5 extra_dbits_bound (tr_extra_dbits R6a) (arr_get extra_dbits_a) 30%nat. Qed.
Lemma extra_blbits_readA : forall i a v, 0 <= i < 19 -> a = tr_extra_blbits R6a + 4 * i -> v = arr_get extra_blbits_a i ->
  exists bs, rdn segs m (zw a) 4 = Some bs /\ bytes_le_to_Z bs = v.
Proof. rd4 7 extra_blbits_bound (tr_extra_blbits R6a) (arr_get extra_blbits_a) 19%nat. Qed.

Lemma extra_lbits_cellsA : cells segs m (tr_extra_lbits R6a) 4 4 29 (arr_get extra_lbits_a).
Proof. getchk 3. bounds. intros i Hi. apply (tab_cell4 segs m _ _ 29%nat); [assumption | clear_tab | lia | lia | lia]. Qed.
Lemma base_length_cellsA : cells segs m (tr_base_length R6a) 4 4 29 (arr_get base_length_a).
Proof. getchk 4. bounds. intros i Hi. apply (tab_cell4 segs m _ _ 29%nat); [assumption | clear_tab | lia | lia | lia]. Qed.
Lemma extra_dbits_cellsA : cells segs m (tr_extra_dbits R6a) 4 4 30 (arr_get extra_dbits_a).
Proof. getchk 5. bounds. intros i Hi. apply (tab_cell4 segs m _ _ 30%nat); [assumption | clear_tab | lia | lia | lia]. Qed.
Lemma base_dist_cellsA : cells segs m (tr_base_dist R6a) 4 4 30 (arr_get base_dist_a).
Proof. getchk 6. bounds. intros i Hi. apply (tab_cell4 segs m _ _ 30%nat); [assumption | clear_tab | lia | lia | lia]. Qed.
Lemma extra_blbits_cellsA : cells segs m (tr_extra_blbits R6a) 4 4 19 (arr_get extra_blbits_a).
Proof. getchk 7. bounds. intros i Hi. apply (tab_cell4 segs m _ _ 19%nat); [assumption | clear_tab | lia | lia | lia]. Qed.

Lemma static_ltree_cellsA :
  cells segs m (tr_static_ltree R6a) 4 2 288 (arr_get static_ltree_fc)
  /\ cells segs m (tr_static_ltree R6a + 2) 4 2 288 (arr_get static_ltree_dl).
Proof.
  getchk 8. bounds.
  split; intros i Hi.
  - apply (ct_cell_fc segs m _ _ (arr_get static_ltree_dl) 288%nat); [assumption | clear_tab | lia | lia | lia].
  - replace (tr_static_ltree R6a + 2 + 4 * i) with (tr_static_ltree R6a + 4 * i + 2) by lia.
    apply (ct_cell_dl segs m _ (arr_get static_ltree_fc) _ 288%nat); [assumption | clear_tab | lia | lia | lia].
Qed.

Lemma static_dtree_cellsA :
  cells segs m (tr_static_dtree R6a) 4 2 30 (arr_get static_dtree_fc)
  /\ cells segs m (tr_static_dtree R6a + 2) 4 2 30 (arr_get static_dtree_dl).
Proof.
  getchk 9. bounds.
  split; intros i Hi.
  - apply (ct_cell_fc segs m _ _ (arr_get static_dtree_dl) 30%nat); [assumption | clear_tab | lia | lia | lia].
  - replace (tr_static_dtree R6a + 2 + 4 * i) with (tr_static_dtree R6a + 4 * i + 2) by lia.
    apply (ct_cell_dl segs m _ (arr_get static_dtree_fc) _ 30%nat); [assumption | clear_tab | lia | lia | lia].
Qed.

(* a descriptor's five fields, from its two checks (index k: its 8-byte check; k + 1: its 4-byte one) *)
Local Ltac clear_sdA := intros x Hx; apply (proj2 HRC); unfold SDL_A; cbn in Hx; lia.

Local Ltac sd_fields C8 C4 A :=
  let P0 := fresh "P0" in let P1 := fresh "P1" in let I4 := fresh "I4" in let I5 := fresh "I5" in let I6 := fresh "I6" in
  pose proof (tab_cell8 segs m A _ 4%nat 0 C8 ltac:(clear_sdA) ltac:(lia) ltac:(lia) ltac:(lia)) as P0;
  pose proof (tab_cell8 segs m A _ 4%nat 1 C8 ltac:(clear_sdA) ltac:(lia) ltac:(lia) ltac:(lia)) as P1;
  pose proof (tab_cell4 segs m A _ 8%nat 4 C4 ltac:(clear_sdA) ltac:(lia) ltac:(lia) ltac:(lia)) as I4;
  pose proof (tab_cell4 segs m A _ 8%nat 5 C4 ltac:(clear_sdA) ltac:(lia) ltac:(lia) ltac:(lia)) as I5;
  pose proof (tab_cell4 segs m A _ 8%nat 6 C4 ltac:(clear_sdA) ltac:(lia) ltac:(lia) ltac:(lia)) as I6;
  cbn [sdA_w64 sdA_w32] in P0, P1, I4, I5, I6;
  replace (A + 8 * 0) with A in P0 by lia; replace (A + 8 * 1) with (A + 8) in P1 by lia;
  replace (A + 4 * 4) with (A + 16) in I4 by lia; replace (A + 4 * 5) with (A + 20) in I5 by lia;
  replace (A + 4 * 6) with (A + 24) in I6 by lia;
  repeat split; assumption.

Lemma sdescA_cells : forall t,
  cell segs m (SDAa t) 8 (STP R6a t)
  /\ cell segs m (SDAa t + 8) 8 (EXP R6a t)
  /\ cell segs m (SDAa t + 16) 4 (sd_extra_base t)
  /\ cell segs m (SDAa t + 20) 4 (sd_elems t)
  /\ cell segs m (SDAa t + 24) 4 (sd_max_length t).
Proof.
  intros t.
  pose proof HOK as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & L8 & L4 & D8 & D4 & B8 & B4 & _).
  unfold SDL_A, SDD_A, SDB_A in L8, L4, D8, D4, B8, B4.
  destruct t; cbn [SDAa]; unfold SDL_A, SDD_A, SDB_A.
  - sd_fields L8 L4 constr:(AddrAU.d_static_l_desc).
  - sd_fields D8 D4 constr:(AddrAU.d_static_d_desc).
  - sd_fields B8 B4 constr:(AddrAU.d_static_bl_desc).
Qed.

End Reads.
End FXG.
