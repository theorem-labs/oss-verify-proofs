(*                        (piece             ,                 ;            directs; api r2         , ASan pin         , lps         ):                          =           's            edition (            ) of the 11-15                              (            , 0 replay lines), with ONE change: the 11-15 import D17b.DU.Sp.U_frame_hdr (no r2 twin) re-pointed to      's                            for frame_hdr_fun / hbyte (          's decision       ). Its one image constant, the shadow offset 2147450880 in shz0_of_ablock_full, is the r2 ShadowA.SHB (=                       0x7fff8000, checked); the record destructs follow the r2 ArmStmtA's actx_okA order (its 20-name pattern ends in _). Same names. *)
(* s5 (      ,                 ),            (G2, the ASan ORIGINAL image): Orig/ OWNER EDITION r0 over the mover's
   twin         , which is RED at l.75 (`slotsA_cells`: the patched frame's slot record, which the Orig/ ASpFrame
   does not have). WHAT DIFFERS: THREE LEMMAS AND FOUR LOCAL TACTICS ARE TAKEN OUT, nothing else:
   sprivA_munchVS, sprivA_munchVSS, sprivA_presFA (the spine-private cells across a window / across an arm) and
   csz, csz_in, dj, djs. They speak of the PATCHED frame's parts one by one; for the original's frame (the contract's
   aframeA, ASpInv's sprivA) they are stated and proved again in a NEW text, Orig/DUA/Sp/ASpKitS, which comes with
   ASpInv's next edition. Every other definition, lemma and tactic is the twin's, byte for byte: the windows,
   shz0_munch_band, scratch_okA_munchD, the program-byte lemmas, dvcbnA / vm_rel_fromA, minv_wfcA, the eqon lemmas. *)
(*            ((e) the ASan spine, r0 DRAFT,           , over ArmStmtA r7 / A_minvA r3): the fragment proofs' kit.
   - Windows: a write window W whose intervals lie in one ASan memory range (LayoutA.amem_rng: LowMem or HighMem)
     misses every shadow byte (the band [SHB, HIGHMEM_LO)), and W inside V misses everything outside V.
   - sprivA_munchV: the spine-private cells survive a write window inside V (the join, the loop head's V stores).
   - scratch_okA_munchD: the scratch layer survives a window apart from its four statics and the arena blocks.
   - minv_wfcA: V's cell record is well formed (vmc_wf) under MemInvAo and actx_okA (ArmReadA.rd_pre_ofA without
     its non-empty program premise).
   - dvcbnA / vm_rel_fromA: the D-state / cell-record reductions of DU/Sp/U_fr_lib, here without U's imports. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2 Require Import PSpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2 Require Import PSpInv. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Tr2.Sp Require Import P_frame_hdr.   (*            ,           's word         frame_hdr_fun / hbyte from the r2 one copy; their bodies are the 11-15 U_frame_hdr ones word for word (            ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ASpFrame ASpInv. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpPres ArmReadA A_minvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DslRunD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import SpineStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).

(** ** Windows *)
Definition win_amem (W : list (Z * Z)) : Prop := Forall (fun iv : Z * Z => amem_rng (fst iv) (snd iv - fst iv)) W.
Definition win_in (lo hi : Z) (W : list (Z * Z)) : Prop := Forall (fun iv : Z * Z => lo <= fst iv /\ snd iv <= hi) W.

Lemma win_amem_in : forall W a n, win_in a (a + n) W -> amem_rng a n -> win_amem W.
Proof. intros W a n HW RV. eapply Forall_impl; [| exact HW]. intros [l h] X. cbn in *. unfold amem_rng in *. lia. Qed.

Lemma disjoint_from_in : forall W lo hi A k, win_in lo hi W -> (A + k <= lo \/ hi <= A) -> disjoint_from W A k.
Proof.
  intros W lo hi A k HW H. induction W as [|[l h] W IH]; cbn; [exact I|].
  inversion HW as [|iv W' F1 F2]; subst. cbn in F1. split; [lia| apply IH; exact F2].
Qed.

(** a range inside the shadow band misses a window of ASan memory ranges *)
Lemma disjoint_from_band : forall W A k, win_amem W -> SHB <= A -> A + k <= HIGHMEM_LO -> disjoint_from W A k.
Proof.
  intros W A k HW H1 H2. induction W as [|[l h] W IH]; cbn; [exact I|].
  inversion HW as [|iv W' F1 F2]; subst. cbn in F1. split; [| apply IH; exact F2].
  unfold amem_rng, HIGHMEM_LO, SHB in *. lia.
Qed.

Lemma disjoint_from_sub : forall W a n a' n', disjoint_from W a n -> a <= a' -> a' + n' <= a + n -> disjoint_from W a' n'.
Proof.
  induction W as [|[l h] W IH]; cbn; [intros; exact I|]. intros a n a' n' [H1 H2] X Y. split; [lia| eapply IH; eassumption].
Qed.

(** the shadow of an address below 2^47 lies in the band *)
Lemma shadow_band : forall x, 0 <= x < 2^47 -> SHB <= shadow_of x /\ shadow_of x < HIGHMEM_LO.
Proof. intros x Hx. rewrite shadow_of_div. pose proof (div8_bounds x). unfold SHB, HIGHMEM_LO. lia. Qed.

(** a zero shadow window survives a window of ASan memory ranges *)
Lemma shz0_munch_band : forall W m m' P len, shz0 psegs m P len -> munch W m m' -> win_amem W ->
  0 <= P -> 0 < len -> P + len <= 2^47 -> shz0 psegs m' P len.
Proof.
  intros W m m' P len H MU HW P0 L0 PH. eapply shz0_munchA; [exact H| exact MU|].
  pose proof (div8_bounds P). pose proof (div8_bounds (P + len - 1)).
  apply disjoint_from_band; [exact HW| |]; rewrite ?nshz_val, ?shadow_of_div by lia; unfold SHB, HIGHMEM_LO; lia.
Qed.

(* Orig/ r0: the local tactics csz / csz_in (they named the patched frame's cell lists) are taken out with their
   three users; see the header *)
(** a fragment's window: pieces of V, or of the stack below sp from [LOW] (a callee's frame) *)
Definition win_vs (F : actxA) (LOW : Z) (W : list (Z * Z)) : Prop :=
  Forall (fun iv : Z * Z => (V_A F <= fst iv /\ snd iv <= V_A F + A_V_SIZE) \/ (LOW <= fst iv /\ snd iv <= ac_sp F)) W.

Lemma win_vs_amem : forall F LOW W, win_vs F LOW W -> amem_rng (V_A F) A_V_SIZE -> HIGHMEM_LO <= LOW -> ac_sp F <= 2^47 ->
  win_amem W.
Proof. intros F LOW W HW RV H1 H2. eapply Forall_impl; [| exact HW]. intros [l h] [X|X]; cbn in *; unfold amem_rng in *; lia. Qed.

Lemma disjoint_from_vs : forall F LOW W A k, win_vs F LOW W ->
  (A + k <= V_A F \/ V_A F + A_V_SIZE <= A) -> (A + k <= LOW \/ ac_sp F <= A) -> disjoint_from W A k.
Proof.
  intros F LOW W A k HW H1 H2. induction W as [|[l h] W IH]; cbn; [exact I|].
  inversion HW as [|iv W' F1 F2]; subst. cbn in F1. split; [lia| apply IH; exact F2].
Qed.

(* Orig/ r0: [sprivA_munchVS] (the spine-private cells across a window of V and callee-frame pieces) and its local
   tactic dj are taken out: for the original's frame the lemma is in Orig/DUA/Sp/ASpKitS; see the header *)

(** ** Windows with a callee's stack shadow too (__asan_memset / malloc / free write their stack window's shadow) *)
Definition win_vss (F : actxA) (LOW : Z) (W : list (Z * Z)) : Prop :=
  Forall (fun iv : Z * Z => (V_A F <= fst iv /\ snd iv <= V_A F + A_V_SIZE) \/ (LOW <= fst iv /\ snd iv <= ac_sp F)
                            \/ (shadow_of LOW <= fst iv /\ snd iv <= shadow_of (ac_sp F))) W.

Lemma win_vs_vss : forall F LOW W, win_vs F LOW W -> win_vss F LOW W.
Proof. intros F LOW W HW. eapply Forall_impl; [| exact HW]. intros [l h] [X|X]; [left| right; left]; exact X. Qed.

Lemma disjoint_from_vss : forall F LOW W A k, win_vss F LOW W ->
  (A + k <= V_A F \/ V_A F + A_V_SIZE <= A) -> (A + k <= LOW \/ ac_sp F <= A) ->
  (A + k <= shadow_of LOW \/ shadow_of (ac_sp F) <= A) -> disjoint_from W A k.
Proof.
  intros F LOW W A k HW H1 H2 H3. induction W as [|[l h] W IH]; cbn; [exact I|].
  inversion HW as [|iv W' F1 F2]; subst. cbn in F1. split; [lia| apply IH; exact F2].
Qed.

(** an ASan memory range lies apart from the shadow of the stack below 2^47 *)
Lemma amem_apart_stk_shadow : forall A k LOW SP, amem_rng A k -> 0 <= LOW -> SP <= 2^47 ->
  A + k <= shadow_of LOW \/ shadow_of SP <= A.
Proof.
  intros A k LOW SP RA H1 H2. rewrite !shadow_of_div. pose proof (div8_bounds LOW). pose proof (div8_bounds SP).
  unfold amem_rng, SHB, HIGHMEM_LO in *. lia.
Qed.

(** a range in the shadow band misses a [win_vss] window's V and stack pieces; its stack-shadow pieces by bounds *)
Lemma disjoint_from_vss_band : forall F LOW W A k, win_vss F LOW W ->
  amem_rng (V_A F) A_V_SIZE -> HIGHMEM_LO <= LOW -> ac_sp F <= 2^47 -> SHB <= A -> A + k <= HIGHMEM_LO ->
  (A + k <= shadow_of LOW \/ shadow_of (ac_sp F) <= A) -> disjoint_from W A k.
Proof.
  intros F LOW W A k HW RV HL HS H1 H2 H3. induction W as [|[l h] W IH]; cbn; [exact I|].
  inversion HW as [|iv W' F1 F2]; subst. cbn in F1. split; [| apply IH; exact F2].
  unfold amem_rng, HIGHMEM_LO, SHB in *. lia.
Qed.

(* Orig/ r0: [sprivA_munchVSS] (the same with callee-frame-shadow pieces) and its local tactic djs are taken out:
   in Orig/DUA/Sp/ASpKitS; see the header *)

(** ** The scratch layer across a window apart from its statics and the arena blocks *)
Lemma scratch_okA_munchD : forall W m m' (d d' : DS) LA,
  scratch_okA m d LA -> d_t d' = d_t d -> munch W m m' ->
  disjoint_from W AddrA.d_sc_in 8 -> disjoint_from W AddrA.d_sc_out 8 -> disjoint_from W AddrA.d_sc_dict 8 ->
  disjoint_from W AddrA.d_sc_win 8 -> (forall b, In b LA -> disjoint_from W (ab3_addr b) (ab3_size b)) ->
  scratch_okA m' d' LA.
Proof.
  intros W m m' d d' LA (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & C1 & C2 & C3 & C4
                         & J1 & J2 & J3) ET MU D1 D2 D3 D4 DB.
  unfold scratch_okA. rewrite ET. split; [exact T1|]. split; [exact T2|]. split; [exact T3|]. split; [exact T4|].
  exists LA0, p1, p2, p3, p4, A1, A2, A3, A4, j1, j2, j3. split; [exact ELA|].
  assert (I1 : In (p1, A1, 8208) LA) by (rewrite ELA; apply in_or_app; right; cbn; tauto).
  assert (I2 : In (p2, A2, 16400) LA) by (rewrite ELA; apply in_or_app; right; cbn; tauto).
  assert (I3 : In (p3, A3, 32784) LA) by (rewrite ELA; apply in_or_app; right; cbn; tauto).
  pose proof (DB _ I1) as E1. pose proof (DB _ I2) as E2. pose proof (DB _ I3) as E3. unfold ab3_addr, ab3_size in E1, E2, E3.
  cbn [fst snd] in E1, E2, E3.
  split; [eapply rw_cells_munchD; [exact C1| exact MU| exact D1]|].
  split; [eapply rw_cells_munchD; [exact C2| exact MU| exact D2]|].
  split; [eapply rw_cells_munchD; [exact C3| exact MU| exact D3]|].
  split; [eapply rw_cells_munchD; [exact C4| exact MU| exact D4]|].
  (* (large nat literals are Nat.of_num_uint terms: change, not cbn) *)
  split; [eapply rw_cells_munchD; [exact J1| exact MU|]; change (Z.of_nat (cells_size [CB 8192 j1])) with 8192;
          eapply disjoint_from_sub; [exact E1| lia| lia]|].
  split; [eapply rw_cells_munchD; [exact J2| exact MU|]; change (Z.of_nat (cells_size [CB 16384 j2])) with 16384;
          eapply disjoint_from_sub; [exact E2| lia| lia]|].
  eapply rw_cells_munchD; [exact J3| exact MU|]; change (Z.of_nat (cells_size [CB 32768 j3])) with 32768.
  eapply disjoint_from_sub; [exact E3| lia| lia].
Qed.

(** ** A block of whole granules has zero shadow under any sub-range (AI_block's ablock_shadow) *)
Lemma shz0_of_ablock_full : forall (segs : list Segment) (m : word -> option byte) (A n P len : Z),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablock_shadow m A n -> 0 <= A -> A + n <= 2^60 -> A mod 8 = 0 ->
  n mod 8 = 0 -> A <= P -> P + len <= A + n -> 0 < len ->
  shz0 segs m P len.
Proof.
  intros segs m A n P len SB A0 AN AM NM PA PL L0.
  pose proof (nshz_pos P len ltac:(lia) L0) as Hn.
  unfold shz0, u8ro, bytes_at, shadow_of. rewrite repeat_length.
  assert (NE : Z.of_nat (nshz P len) = (P + len - 1) / 8 - P / 8 + 1)
    by (unfold nshz; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        rewrite Z2Nat.id by (Z.div_mod_to_equations; lia); reflexivity).
  rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. unfold SHB.
  split; [Z.div_mod_to_equations; lia|]. split; [Z.div_mod_to_equations; lia|].
  intros i Hi.
  set (g := P / 8 + Z.of_nat i - A / 8).
  assert (G0 : 0 <= g) by (subst g; Z.div_mod_to_equations; lia).
  assert (G8 : 8 * g + 8 <= n) by (subst g; Z.div_mod_to_equations; lia).
  specialize (SB g G0 ltac:(lia)).
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.wa in SB.
  rewrite Z.shiftr_div_pow2 in SB by lia. change (2 ^ 3) with 8 in SB.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.mrd, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.wa.
  replace (P / 8 + 2147450880 + Z.of_nat i) with (2147450880 + A / 8 + g) by (subst g; lia).
  rewrite SB. rewrite nth_error_repeat by exact Hi.
  replace (8 * g + 8 <=? n) with true by (symmetry; apply Z.leb_le; lia). reflexivity.
Qed.

(** ** The header decoder in the two vocabularies (DU/Sp/U_fr_loop's, here without U's imports) *)
Lemma zbyte_at_to_bytesA : forall prog i, Forall (fun b => 0 <= b < 256) prog -> 0 <= i -> zbyte_at (to_bytes prog) i = OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.znth prog i.
Proof.
  intros prog i FB Hi. unfold zbyte_at, to_bytes, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.znth. rewrite nth_error_map.
  destruct (Z.ltb_spec i 0); [lia|].
  destruct (nth_error prog (Z.to_nat i)) as [b|] eqn:E; cbn.
  - rewrite (nth_error_nth _ _ _ E). pose proof (proj1 (Forall_forall _ _) FB _ (nth_error_In _ _ E)) as R. cbn in R.
    rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 8)%Z with 256. apply Z.mod_small. exact R.
  - apply nth_error_None in E. rewrite nth_overflow by lia. reflexivity.
Qed.

Lemma hbyte_fetchZA : forall prog p, Forall (fun b => 0 <= b < 256) prog -> 0 <= p ->
  hbyte (zlength prog) (to_bytes prog) p = fetchZ prog p.
Proof.
  intros prog p FB Hp. unfold hbyte, fetchZ. destruct (Z.ltb_spec p (zlength prog)); [| reflexivity].
  rewrite zbyte_at_to_bytesA by assumption. reflexivity.
Qed.

Lemma fetchZ_sndA : forall prog p, p <= snd (fetchZ prog p) <= Z.max p (zlength prog).
Proof. intros prog p. unfold fetchZ. destruct (Z.ltb_spec p (zlength prog)); cbn; lia. Qed.

Lemma frame_hdr_fun_hdrZA : forall prog pc, Forall (fun b => 0 <= b < 256) prog -> 0 <= pc ->
  frame_hdr_fun (zlength prog) (to_bytes prog) pc = hdrZ prog pc.
Proof.
  intros prog pc FB Hpc. unfold frame_hdr_fun, hdrZ.
  rewrite (hbyte_fetchZA prog pc) by assumption. pose proof (fetchZ_sndA prog pc) as R1. destruct (fetchZ prog pc) as [raw p1]. cbn in R1.
  rewrite (hbyte_fetchZA prog p1) by (try assumption; lia). pose proof (fetchZ_sndA prog p1) as R2. destruct (fetchZ prog p1) as [lenb p2]. cbn in R2.
  destruct (lenb =? 255).
  - rewrite (hbyte_fetchZA prog p2) by (try assumption; lia). pose proof (fetchZ_sndA prog p2) as R3. destruct (fetchZ prog p2) as [lo p3]. cbn in R3.
    rewrite (hbyte_fetchZA prog p3) by (try assumption; lia). destruct (fetchZ prog p3) as [hi p4]. reflexivity.
  - reflexivity.
Qed.

(** ** D-state and cell-record reductions (DU/Sp/U_fr_lib's dvcbn / vm_rel_from) *)
Ltac dvcbnA :=
  cbn [d_prog d_pc d_op_off d_fe d_cfg d_repeats d_terse d_step_max d_budget d_steps d_n_ok d_n_liberr d_n_skip d_saw_liberr d_last_rc
       d_n_chk d_n_fail d_failed d_alloc_base d_out_bytes d_out_written d_digest d_out d_rng d_arena d_live d_arena_calls d_h d_blocks d_bits
       d_nbits d_sched32 d_alloc_n d_t
       sd_prog sd_pc sd_op_off sd_fe sd_cfg sd_repeats sd_terse sd_step_max sd_budget sd_steps sd_n_ok sd_n_liberr sd_n_skip sd_saw_liberr
       sd_last_rc sd_n_chk sd_n_fail sd_failed sd_alloc_base sd_out_bytes sd_out_written sd_digest sd_out sd_rng sd_arena sd_live sd_arena_calls
       sd_h sd_blocks sd_bits sd_nbits sd_sched32 sd_alloc_n sd_t
       app mv_prog mv_prog_len mv_pc mv_op_off mv_frame_end mv_cfg mv_cfg_len mv_repeats mv_terse mv_step_max
       mv_budget mv_steps mv_n_ok mv_n_liberr mv_n_skip mv_saw_liberr mv_last_rc mv_n_chk mv_n_fail mv_failed mv_alloc_base mv_out_bytes
       mv_out_written mv_digest mv_rng mv_arena mv_live mv_h mv_bits mv_nbits mv_scratch
       set_pc set_op_off set_fe set_hdr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.VmCells.set_bits OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.VmCells.set_h OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.VmCells.set_arena OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.VmCells.set_out OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.VmCells.set_rng fst snd].
Ltac dvcbnA_in H :=
  cbn [d_prog d_pc d_op_off d_fe d_cfg d_repeats d_terse d_step_max d_budget d_steps d_n_ok d_n_liberr d_n_skip d_saw_liberr d_last_rc
       d_n_chk d_n_fail d_failed d_alloc_base d_out_bytes d_out_written d_digest d_out d_rng d_arena d_live d_arena_calls d_h d_blocks d_bits
       d_nbits d_sched32 d_alloc_n d_t
       sd_prog sd_pc sd_op_off sd_fe sd_cfg sd_repeats sd_terse sd_step_max sd_budget sd_steps sd_n_ok sd_n_liberr sd_n_skip sd_saw_liberr
       sd_last_rc sd_n_chk sd_n_fail sd_failed sd_alloc_base sd_out_bytes sd_out_written sd_digest sd_out sd_rng sd_arena sd_live sd_arena_calls
       sd_h sd_blocks sd_bits sd_nbits sd_sched32 sd_alloc_n sd_t
       app mv_prog mv_prog_len mv_pc mv_op_off mv_frame_end mv_cfg mv_cfg_len mv_repeats mv_terse mv_step_max
       mv_budget mv_steps mv_n_ok mv_n_liberr mv_n_skip mv_saw_liberr mv_last_rc mv_n_chk mv_n_fail mv_failed mv_alloc_base mv_out_bytes
       mv_out_written mv_digest mv_rng mv_arena mv_live mv_h mv_bits mv_nbits mv_scratch
       set_pc set_op_off set_fe set_hdr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.VmCells.set_bits OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.VmCells.set_h OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.VmCells.set_arena OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.VmCells.set_out OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.VmCells.set_rng fst snd] in H.

Ltac vm_rel_fromA REL :=
  let E1 := fresh "E" in
  pose proof REL as E1; unfold vm_rel in E1 |- *; dvcbnA_in E1; dvcbnA;
  repeat match type of E1 with _ /\ _ => destruct E1 as [? E1] end;
  repeat split; try assumption; try reflexivity; try congruence; try lia.

(** ** V's cell record is well formed *)
Section Open.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.

  Lemma minv_wfcA : forall F RNG (d : DS) st m c LA LBL errv,
    actx_okA F -> MemInvAo librep hp AI glob_shzA F RNG d st m c LA LBL errv -> vmc_wf c.
  Proof.
    intros F RNG d st m c LA LBL errv AOK MO.
    destruct MO as (V & REL & WF & CH & SCR & HEAP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VHU & PENA).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VLOC0 & SMF3 & UZ2 & UZ1 & RV & VIM & VAB & SMF0 & SMF3b & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (AR : 0 <= mv_arena c < 2^64).
    { clear - CH HEAP AH. revert CH. generalize (d_arena d) as ar. intros ar CH.
      destruct ar as [|[b t] ar]; destruct LA as [|[[b' A0] sz] LA']; cbn in CH; try contradiction; [lia|].
      destruct CH as (_ & _ & -> & A0P & _ & _).
      assert (INA : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap b') A0 sz)
                       (map to_ablock (ac_lb F ++ ((b', A0, sz) :: LA') ++ LBL) ++ ac_fk F)).
      { apply in_or_app. left. apply in_map_iff. exists (b', A0, sz). split; [reflexivity|]. apply in_or_app. right. apply in_or_app. left. left. reflexivity. }
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HEAP INA) as (_ & BS & BB). cbn in BS, BB. lia. }
    assert (SL : length (mv_scratch c) = 64%nat) by exact (proj1 (VAT_lengthsA librep glob_shzA _ _ _ V)).
    pose proof (blkA_range AI (ac_L F) RNG (psa_m st) F LA LBL m (ac_buf F) HEAP ltac:(apply in_or_app; left; exact INB)) as (BK & B1 & B2).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in BK.
    pose proof (vw_prog_len _ WF). pose proof (vw_cfg_len _ WF).
    eapply (vm_rel_wfA hp (ac_pay F) (ac_cfg F) d c REL WF); try exact AR; try exact SL; unfold Prelim.zlength in *; lia.
  Qed.
End Open.

(** ** Pointwise transports: a fact over a range survives a step that keeps every byte (and its writability) there *)
Section Eqon.
Context {rc : runConstT}.
Definition eqon (m m' : mem) (a : Z) : Prop :=
  m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None).

Lemma bytes_at_eqon : forall m m' A bs, bytes_at psegs m A bs ->
  (forall a, A <= a < A + Z.of_nat (length bs) -> m' (Mem.wa a) = m (Mem.wa a)) -> bytes_at psegs m' A bs.
Proof.
  intros m m' A bs (Ha & Hl & H) E. split; [lia|]. split; [lia|].
  intros i Hi. unfold Mem.mrd. rewrite E by lia. apply H. exact Hi.
Qed.

Lemma wr_at_eqon : forall m m' A n, wr_at psegs m A n ->
  (forall a, A <= a < A + n -> wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None) -> wr_at psegs m' A n.
Proof. intros m m' A n (Ha & Hn & H) E. split; [lia|]. split; [lia|]. intros i Hi. apply E; [lia| apply H, Hi]. Qed.

Lemma rw_cells_eqon : forall m m' A cs, rw_cells psegs m A cs ->
  (forall a, A <= a < A + Z.of_nat (cells_size cs) -> eqon m m' a) -> rw_cells psegs m' A cs.
Proof.
  intros m m' A cs [[Hwf Hb] Hw] E. split; [split; [exact Hwf|]|].
  - eapply bytes_at_eqon; [exact Hb|]. rewrite cells_bytes_length by assumption. intros a Ha. apply (E a Ha).
  - eapply wr_at_eqon; [exact Hw|]. intros a Ha. apply (E a Ha).
Qed.

Lemma stk_eqon : forall m m' lo hi, stk psegs m lo hi -> (forall a, lo <= a < hi -> eqon m m' a) -> stk psegs m' lo hi.
Proof.
  intros m m' lo hi (S0 & S1 & S2) E. split; [exact S0|]. split; [exact S1|].
  intros a Ha. destruct (S2 a Ha) as (WV & b & Hb). destruct (E a Ha) as [E1 E2]. split; [exact (E2 WV)|].
  exists b. rewrite <- Hb. unfold Mem.mrd. rewrite E1. reflexivity.
Qed.

Lemma shz0_eqon : forall m m' P len, shz0 psegs m P len ->
  (forall a, shadow_of P <= a < shadow_of P + Z.of_nat (nshz P len) -> eqon m m' a) -> shz0 psegs m' P len.
Proof.
  intros m m' P len H E. unfold shz0, u8ro in *. eapply bytes_at_eqon; [exact H|]. rewrite repeat_length.
  intros a Ha. apply (E a Ha).
Qed.

Lemma shw_eqon : forall m m' P len, shw psegs m P len ->
  (forall a, shadow_of P <= a < shadow_of P + Z.of_nat (nshz P len) -> eqon m m' a) -> shw psegs m' P len.
Proof. intros m m' P len H E. unfold shw in *. eapply wr_at_eqon; [exact H|]. intros a Ha. apply (E a Ha). Qed.

(** a shadow byte is the shadow of the first byte of its granule *)
Lemma shadow_of_granule : forall a, SHB <= a -> shadow_of (8 * (a - SHB)) = a.
Proof. intros a H. rewrite shadow_of_div. replace (8 * (a - SHB)) with ((a - SHB) * 8) by lia. rewrite Z.div_mul by lia. lia. Qed.

(* Orig/ r0: [sprivA_presFA] (the spine-private cells across an arm, from the arm post's presFA) is taken out: in
   the original the arm hands the frame back itself (ArmStmtA.arm_postA's aframeA / afkA); the lemma's twin for
   that form is in Orig/DUA/Sp/ASpKitS; see the header *)
End Eqon.
