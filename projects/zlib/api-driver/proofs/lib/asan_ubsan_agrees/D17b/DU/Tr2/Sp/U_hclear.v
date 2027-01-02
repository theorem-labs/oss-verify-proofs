(*                        for        (           ,    ;                       ): D17b/DU/Tr2/Sp/U_hclear.v = the 11-15 w2
   D17b/DU/Sp/U_hclear.v (md5                                 ) with the imports only changed: D17b.DU.Sp.USpVm -> D17b.DU.Tr2.PSpFrame.
   The r2 UBSan pin's code is the 11-15 walk instruction for instruction (            dis/ubsan_dsl_*.dis). Same
   lemma names, same statements: dsl_hclear_seg. U_u8 / U_u32 / USpTac are imported as built for r2 (   ,    ). *)
(* RELOCATED Tgt_checksum_fuzzer_dsl_ubsan -> Tgt_checksum_fuzzer_dsl_ubsan (cross-target law du7) by                                       from                                   + SPEC                                                      literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [comment removed for export]











 *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
(* tablify: table AddrU.v md5                                 , map                *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition U_DSL_HCLEAR : Z := AddrU.f_dsl_hclear.
Definition U_DEFLATE_END : Z := AddrU.f_deflateEnd.
Definition U_INFLATE_END : Z := AddrU.f_inflateEnd.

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

Lemma dsl_hclear_seg : forall (Q : machine_state -> Prop) (vA slot : Z) (v : vmc) (k p n : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  VAT psegs m vA v -> vmc_wf v -> vA mod 8 = 0 -> 0 < vA -> vA + VSIZE <= 2^64 -> mem_inv psegs m ->
  0 <= slot < 16 -> nth_error (mv_h v) (Z.to_nat slot) = Some (k, p, n) ->
  (* exit 1: empty slot, nothing happens *)
  (k = 0 -> forall (y10 y11 y12 : word),
     evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 y10 y11 y12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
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
           F (Z_to_bv 64 U_DEFLATE_END) fc None m' (seg_rom psegs))) ->
  (* exit 4: K_INF: at inflateEnd's entry *)
  (k = 4 -> forall (m' : word -> option byte) (y11 y12 y13 : word),
     VAT psegs m' vA (set_h v (hclear_list (mv_h v) (Z.to_nat slot))) ->
     munch [(vA + VH_OFF + 24 * slot, vA + VH_OFF + 24 * slot + 24)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 p) y11 y12 y13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 U_INFLATE_END) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 slot) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 U_DSL_HCLEAR) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros V WF AL VP VB MI SL NTH K0 K1 K3 K4. unfold VSIZE, VH_OFF in *.
  pose proof (wf_h_len v WF) as HL. pose proof (wf_h v WF) as HWF.
  pose proof (proj1 (Forall_forall _ _) HWF _ (nth_error_In _ _ NTH)) as EWF. cbn in EWF. unfold zi31, zu64 in EWF.
  pose proof (munch_refl [(vA + 192 + 24 * slot, vA + 192 + 24 * slot + 24)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* open the handle array at [slot] *)
  apply (proj1 (VAT_hsplit psegs m vA v HL)) in V. destruct V as (VLO & VH & VHI).
  destruct (nth_error_split _ _ _ NTH) as (pre & post & EHS & LPRE). rewrite EHS in VH.
  apply (proj1 (hcells_split3 psegs m (vA + 192) pre (k, p, n) post)) in VH. destruct VH as (VH1 & VE & VH2).
  rewrite LPRE, Z2Nat.id in VE, VH2 by lia. unfold hcell in VE.
  remember (vA + 192 + 24 * slot) as hA eqn:EhA.
  unfold U_DSL_HCLEAR.
  (* andi ; bnez -> trap *)
  zstep. zstep. rewrite (land7_mod8 vA) by lia. br_f G0. clear G0.
  (* li 16 ; bgeu slot,16 -> trap *)
  zstep. zstep. br_f G1. clear G1.
  (* addi &h[0] ; slli ; slli ; sub ; xori ; bltu -> trap ; add *)
  zstep. zstep. zstep. zstep. rewrite (shl_mod64_small slot 5), (shl_mod64_small slot 3) by lia.
  replace (slot * 2^5 - slot * 2^3) with (24 * slot) by lia.
  zstep. rewrite (lxor_ones64 (vA + 192)) by lia.
  zstep. br_f G2. clear G2.
  zstep. rewrite <- EhA.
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
    - apply (proj2 (hcells_split3 psegs _ (vA + 192) pre hzero post)). rewrite LPRE, Z2Nat.id by lia. rewrite <- EhA.
      split; [| split].
      + eapply rw_cells_transport; [exact VH1| exact MU| exact WM| cbn; rewrite hcells_size, LPRE, Nat2Z.inj_mul, Z2Nat.id by lia; cbn; lia].
      + unfold hcell, hzero. exact VE.
      + eapply rw_cells_transport; [exact VH2| exact MU| exact WM| cbn; lia].
    - eapply rw_cells_transport; [exact VHI| exact MU| exact WM| cbn; lia]. }
  clear VLO VH1 VE VH2 VHI.
  (* beq kind,4 -> inflateEnd *)
  zstep. destruct (Z.eq_dec k 4) as [E4|N4].
  { br_t G4. clear G4. zstep. eapply (K4 E4); [exact V'| exact MU| exact WM| exact MI]. }
  br_f G4. clear G4.
  (* li 3 ; bne kind,3 -> ret ; j deflateEnd *)
  zstep. zstep. destruct (Z.eq_dec k 3) as [E3|N3].
  { br_f G5. clear G5. zstep. eapply (K3 E3); [exact V'| exact MU| exact WM| exact MI]. }
  br_t G5. clear G5. zstep. eapply (K1 Nk N3 N4); [exact V'| exact MU| exact WM| exact MI].
Qed.
