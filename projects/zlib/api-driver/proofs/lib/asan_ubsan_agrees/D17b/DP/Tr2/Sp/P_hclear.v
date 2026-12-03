(*                          (          ): D17b/DP/Tr2/Sp/P_hclear.v = the 11-15 w2 D17b/DP/Sp/P_hclear.v (md5 in                 ) with ONE change: the frame import D17b.DP.Sp.PSpFrame -> D17b.DP.Tr2.PSpFrame (r2 vocabulary). The r2 plain dsl_hclear is the 11-15 code word for word. Proves P_dsl_hclear_seg (same name, same statement). *)
(* RELOCATED Src_zlib_checksum_fuzzer_dsl -> Src_zlib_checksum_fuzzer_dsl (cross-target law dp7) by                                       from                                   + SPEC                                                      literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [comment removed for export]








 *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
(* tablify: table AddrP.v md5                                 , map                *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition P_DEFLATE_END : Z := AddrP.f_deflateEnd.
Definition P_INFLATE_END : Z := AddrP.f_inflateEnd.

(** the handle list with slot [i] cleared *)
Definition hclear_list (hs : list (Z * Z * Z)) (i : nat) : list (Z * Z * Z) := firstn i hs ++ hzero :: skipn (S i) hs.

Lemma hclear_list_length : forall hs i, (i < length hs)%nat -> length (hclear_list hs i) = length hs.
Proof. intros hs i H. unfold hclear_list. rewrite length_app, length_firstn. cbn [length]. rewrite length_skipn. lia. Qed.

Lemma hclear_list_wf : forall hs i, Forall h_wf hs -> Forall h_wf (hclear_list hs i).
Proof.
  intros hs i F. unfold hclear_list. apply Forall_app. split; [apply Forall_firstn'; exact F|].
  constructor; [cbn; unfold zi31, zu64; lia|]. apply Forall_skipn'. exact F.
Qed.

Lemma set_h_wf : forall v hs, vmc_wf v -> length hs = NHANDLES -> Forall h_wf hs -> vmc_wf (set_h v hs).
Proof. intros v hs WF L F. destruct WF; split; cbn; assumption. Qed.

Lemma P_dsl_hclear_seg : forall (Q : machine_state -> Prop) (vA slot : Z) (v : vmc) (k p n : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  VAT psegs m vA v -> vmc_wf v -> 0 <= vA -> vA + VSIZE <= 2^64 -> mem_inv psegs m ->
  0 <= slot < 16 -> nth_error (mv_h v) (Z.to_nat slot) = Some (k, p, n) ->
  (* exit 1: empty slot, nothing happens *)
  (k = 0 -> forall (y11 y12 : word),
     evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) y11 y12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (ret_pc x1) fc None m (seg_rom psegs))) ->
  (* exit 2: a kind without destructor (K_RAW, K_ZBUF, junk): slot cleared, return *)
  (k <> 0 -> k <> 3 -> k <> 4 -> forall (m' : word -> option byte) (y11 y12 y13 : word),
     VAT psegs m' vA (set_h v (hclear_list (mv_h v) (Z.to_nat slot))) ->
     munch [(vA + VH_OFF + 24 * slot, vA + VH_OFF + 24 * slot + 24)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 p) y11 y12 y13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (ret_pc x1) fc None m' (seg_rom psegs))) ->
  (* exit 3: K_DEF: at deflateEnd's entry with a0 = p, the slot already cleared *)
  (k = 3 -> forall (m' : word -> option byte) (y11 y12 y13 : word),
     VAT psegs m' vA (set_h v (hclear_list (mv_h v) (Z.to_nat slot))) ->
     munch [(vA + VH_OFF + 24 * slot, vA + VH_OFF + 24 * slot + 24)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 p) y11 y12 y13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_DEFLATE_END) fc None m' (seg_rom psegs))) ->
  (* exit 4: K_INF: at inflateEnd's entry *)
  (k = 4 -> forall (m' : word -> option byte) (y11 y12 y13 : word),
     VAT psegs m' vA (set_h v (hclear_list (mv_h v) (Z.to_nat slot))) ->
     munch [(vA + VH_OFF + 24 * slot, vA + VH_OFF + 24 * slot + 24)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 p) y11 y12 y13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_INFLATE_END) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 slot) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 P_DSL_HCLEAR) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros V WF VP VB MI SL NTH K0 K1 K3 K4. unfold VSIZE, VH_OFF in *.
  pose proof (wf_h_len v WF) as HL. pose proof (wf_h v WF) as HWF.
  pose proof (proj1 (Forall_forall _ _) HWF _ (nth_error_In _ _ NTH)) as EWF. cbn in EWF. unfold zi31, zu64 in EWF.
  pose proof (munch_refl [(vA + 192 + 24 * slot, vA + 192 + 24 * slot + 24)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* open the handle array at [slot] *)
  apply (proj1 (VAT_hsplit psegs m vA v HL)) in V. destruct V as (VLO & VH & VHI).
  destruct (nth_error_split _ _ _ NTH) as (pre & post & EHS & LPRE). rewrite EHS in VH.
  apply (proj1 (hcells_split3 psegs m (vA + 192) pre (k, p, n) post)) in VH. destruct VH as (VH1 & VE & VH2).
  rewrite LPRE, Z2Nat.id in VE, VH2 by lia. unfold hcell in VE.
  remember (vA + 24 * slot) as hB eqn:EhB.
  replace (vA + 192 + 24 * slot) with (hB + 192) in VE, MU by lia.
  replace (vA + 192 + 24 * slot + 24) with (hB + 192 + 24) in MU, VH2 by lia.
  unfold P_DSL_HCLEAR.
  (* slli x12 = slot<<3 ; slli x11 = slot<<5 ; sub ; add x12 = vA + 24*slot *)
  zstep. zstep. zstep. zstep. rewrite (shl_mod64_small slot 5), (shl_mod64_small slot 3) by lia.
  replace (slot * 2^5 - slot * 2^3) with (24 * slot) by lia. rewrite <- EhB.
  (* lw kind ; beqz kind -> ret *)
  zstep. rewrite (sx32_small k) by lia. zstep.
  destruct (Z.eq_dec k 0) as [Ek|Nk].
  { (* exit 1 *) br_t G3. clear G3. zstep. apply (K0 Ek). }
  br_f G3. clear G3.
  (* ld p ; li 4 ; sw 0 ; sd 0 ; sd 0  -- the far chunks (other symbolic base) hidden from the store automation *)
  pose proof (conj VLO (conj VH1 (conj VH2 VHI))) as KEEP. clear VLO VH1 VH2 VHI.
  zstep. zstep. zstep. zstep. zstep.
  destruct KEEP as (VLO & VH1 & VH2 & VHI).
  (* the cleared slot, as the V chunk of [set_h v (hclear_list ..)] *)
  assert (HC : hclear_list (mv_h v) (Z.to_nat slot) = pre ++ hzero :: post).
  { unfold hclear_list. rewrite EHS. rewrite firstn_app, LPRE, firstn_all2, Nat.sub_diag by lia. cbn [firstn]. rewrite app_nil_r.
    rewrite skipn_app, LPRE. replace (S (Z.to_nat slot) - Z.to_nat slot)%nat with 1%nat by lia.
    rewrite (skipn_all2 pre) by lia. reflexivity. }
  assert (HCL : length (hclear_list (mv_h v) (Z.to_nat slot)) = NHANDLES).
  { rewrite hclear_list_length; [exact HL|]. rewrite HL. unfold NHANDLES. lia. }
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
    assert (V' : VAT psegs mx vA (set_h v (hclear_list (mv_h v) (Z.to_nat slot)))) end.
  { apply (proj2 (VAT_hsplit psegs _ vA (set_h v (hclear_list (mv_h v) (Z.to_nat slot))) HCL)).
    cbn [mv_h set_h]. rewrite HC.
    split; [| split].
    - eapply rw_cells_transport; [exact VLO| exact MU| exact WM| cbn; lia].
    - apply (proj2 (hcells_split3 psegs _ (vA + 192) pre hzero post)). rewrite LPRE, Z2Nat.id by lia.
      split; [| split].
      + eapply rw_cells_transport; [exact VH1| exact MU| exact WM| cbn; rewrite hcells_size, LPRE, Nat2Z.inj_mul, Z2Nat.id by lia; cbn; lia].
      + unfold hcell, hzero. replace (vA + 192 + 24 * slot) with (hB + 192) by lia. exact VE.
      + eapply rw_cells_transport; [exact VH2| exact MU| exact WM| cbn; lia].
    - eapply rw_cells_transport; [exact VHI| exact MU| exact WM| cbn; lia]. }
  clear VLO VH1 VE VH2 VHI.
  replace (hB + 192) with (vA + 192 + 24 * slot) in MU by lia. replace (hB + 192 + 24) with (vA + 192 + 24 * slot + 24) in MU by lia.
  (* beq kind,4 -> inflateEnd *)
  zstep. destruct (Z.eq_dec k 4) as [E4|N4].
  { br_t G4. clear G4. zstep. eapply (K4 E4); [exact V'| exact MU| exact WM| exact MI]. }
  br_f G4. clear G4.
  (* li 3 ; bne kind,3 -> ret ; j deflateEnd *)
  zstep. zstep. destruct (Z.eq_dec k 3) as [E3|N3].
  { br_f G5. clear G5. zstep. eapply (K3 E3); [exact V'| exact MU| exact WM| exact MI]. }
  br_t G5. clear G5. zstep. eapply (K1 Nk N3 N4); [exact V'| exact MU| exact WM| exact MI].
Qed.
