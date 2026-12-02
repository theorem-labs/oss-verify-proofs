(*                        for        (           ,    ;                       ): D17b/DU/Tr2/Sp/H_hput.v = the 11-15 w2
   D17b/DU/Sp/H_hput.v (md5                                 ) with the imports only changed: D17b.DU.Sp.USpVm -> D17b.DU.Tr2.PSpFrame; D17b.DU.Sp.U_hclear -> D17b.DU.Tr2.Sp.U_hclear.
   The r2 UBSan pin's code is the 11-15 walk instruction for instruction (            dis/ubsan_dsl_*.dis). Same
   lemma names, same statements: dsl_hput_seg, dsl_hput_tail. U_u8 / U_u32 / USpTac are imported as built for r2 (   ,    ).
        two comments' 11-15 absolute address written as symbol+offset (dsl_hput+0x40 = U_HPUT_RET, as in the proof); no other change. *)
(* RELOCATED Tgt_checksum_fuzzer_dsl_ubsan -> Tgt_checksum_fuzzer_dsl_ubsan (cross-target law du7) by                                       from                                   + SPEC                                                      literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [comment removed for export]












 *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                 , map                *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import U_u8. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import U_u32. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require Import U_hclear.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition U_DSL_HPUT : Z := AddrU.f_dsl_hput.
Definition U_HPUT_RET : Z := (addr! (AddrU.f_dsl_hput + 0x40)).      (** dsl_hclear's return address inside dsl_hput *)

Definition hput_list (hs : list (Z * Z * Z)) (i : nat) (e : Z * Z * Z) : list (Z * Z * Z) := firstn i hs ++ e :: skipn (S i) hs.

Lemma hput_list_length : forall hs i e, (i < length hs)%nat -> length (hput_list hs i e) = length hs.
Proof. intros hs i e H. unfold hput_list. rewrite length_app, length_firstn. cbn [length]. rewrite length_skipn. lia. Qed.
Lemma hput_list_wf : forall hs i e, Forall h_wf hs -> h_wf e -> Forall h_wf (hput_list hs i e).
Proof.
  intros hs i e WF We. unfold hput_list. apply Forall_app. split; [apply Forall_firstn'; exact WF|].
  constructor; [exact We|]. apply Forall_skipn'. exact WF.
Qed.
Lemma hput_wf : forall v i e, vmc_wf v -> (i < NHANDLES)%nat -> h_wf e -> vmc_wf (set_h v (hput_list (mv_h v) i e)).
Proof.
  intros v i e WF Hi He. apply set_h_wf; [exact WF | | apply hput_list_wf; [exact (wf_h v WF) | exact He]].
  rewrite hput_list_length; [exact (wf_h_len v WF) | rewrite (wf_h_len v WF); exact Hi].
Qed.
Lemma hput_list_at : forall pre e0 post e, hput_list (pre ++ e0 :: post) (length pre) e = pre ++ e :: post.
Proof.
  intros pre e0 post e. unfold hput_list. rewrite firstn_app, firstn_all, Nat.sub_diag. cbn [firstn]. rewrite app_nil_r.
  rewrite skipn_app. replace (S (length pre) - length pre)%nat with 1%nat by lia. rewrite skipn_all2 by lia. reflexivity.
Qed.
(** clearing then storing = storing *)
Lemma hput_after_hclear : forall hs i e, (i < length hs)%nat -> hput_list (hclear_list hs i) i e = hput_list hs i e.
Proof.
  intros hs i e Hi. unfold hput_list, hclear_list.
  rewrite firstn_app, length_firstn, Nat.min_l, Nat.sub_diag, firstn_firstn, Nat.min_id by lia. cbn [firstn]. rewrite app_nil_r.
  f_equal. f_equal. rewrite skipn_app, length_firstn, Nat.min_l by lia. replace (S i - i)%nat with 1%nat by lia.
  rewrite skipn_firstn_comm. replace (i - S i)%nat with 0%nat by lia. cbn. reflexivity.
Qed.

(* ================================================================= *)
(** ** the tail: dsl_hput+0x40 .. ret, over ANY record (the destructor may have run before it) *)
(* ================================================================= *)
Definition hput_tail_post (ra : word) (x3 x4 : word) (s0 s1 : word) (x16 x17 : word) (s2 s3 s4 : word) (x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (sp vA : Z) (vv : vmc) (slot kind p n : Z) (lo : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists (x5 x6 x7 x10 x11 x12 x13 x14 x15 : word) (m' : word -> option byte),
    ms' = MS (mkR ra (Z_to_bv 64 sp) x3 x4 x5 x6 x7 s0 s1 x10 x11 x12 x13 x14 x15 x16 x17 s2 s3 s4
                 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [(vA + 192 + 24 * slot, vA + 192 + 24 * slot + 24); (sp - 48, sp)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ VAT psegs m' vA (set_h vv (hput_list (mv_h vv) (Z.to_nat slot) (kind, p, n))) /\ stk psegs m' lo sp.

Section Tail.
  Lemma dsl_hput_tail : forall (sp vA : Z) (vv : vmc) (slot kind p n lo : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (ra s0 s1 s2 s3 s4 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA vv -> vmc_wf vv -> vA mod 8 = 0 -> 0 < vA -> vA + VSIZE <= 2^64 -> mem_inv psegs m ->
    0 <= slot < 16 -> 0 <= kind < 2^31 -> zu64 p -> zu64 n ->
    stk psegs m lo (sp + -48) -> 0 <= lo -> lo + 48 <= sp -> sp <= vA -> sp <= 2^64 ->
    rw_cells psegs m (sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
    evt psegs (hput_tail_post ra x3 x4 s0 s1 x16 x17 s2 s3 s4 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc sp vA vv slot kind p n lo m)
      (MS (mkR (Z_to_bv 64 U_HPUT_RET) (Z_to_bv 64 (sp + -48)) x3 x4 x5 x6 x7 (Z_to_bv 64 n) (Z_to_bv 64 p) x10 x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 kind) (Z_to_bv 64 vA) (Z_to_bv 64 slot) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 U_HPUT_RET) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V WF AL VP VB MI SL HK Hp Hn ST LO0 LO SEPV SPH FR. unfold VSIZE, U_HPUT_RET in *. unfold zu64 in Hp, Hn.
    pose proof (wf_h_len vv WF) as HL. pose proof HL as HL16. unfold NHANDLES in HL16.
    pose proof (proj1 (VAT_hsplit psegs m vA vv HL) V) as (VLO & VH & VHI).
    destruct (nth_error (mv_h vv) (Z.to_nat slot)) as [e|] eqn:NE; [| apply nth_error_None in NE; lia].
    destruct (nth_error_split (mv_h vv) (Z.to_nat slot) _ NE) as (pre & post & SPLIT & LPRE).
    pose proof VH as VH0. rewrite SPLIT in VH0. apply (hcells_split3 psegs) in VH0. destruct VH0 as (VPRE & VE & VPOST). rewrite LPRE, Z2Nat.id in VE, VPOST by lia.
    destruct e as [[kj pj] nj]. unfold hcell in VE. remember (vA + 192 + 24 * slot) as hA eqn:EhA.
    pose proof (munch_refl [(hA, hA + 24); (sp - 48, sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* alignment guard ; &h[0] ; 24 slot ; no-wrap guard ; add *)
    zstep. zstep. rewrite (land7_mod8 vA) by lia. br_f K0. clear K0.
    zstep. zstep. zstep. zstep. rewrite (shl_mod64_small slot 5), (shl_mod64_small slot 3) by lia.
    replace (slot * 2^5 - slot * 2^3) with (24 * slot) by lia.
    zstep. rewrite (lxor_ones64 (vA + 192)) by lia. zstep. br_f K1. clear K1.
    zstep. replace (vA + 192 + 24 * slot) with hA by exact EhA.
    (* sw kind ; sd p ; sd n — the other V chunks hidden from the store automation (other symbolic base) *)
    pose proof (conj VLO (conj VPRE (conj VPOST VHI))) as KEEP. clear VLO VPRE VPOST VHI VH V.
    zstep. zstep. zstep.
    destruct KEEP as (VLO & VPRE & VPOST & VHI).
    (* epilogue ; ret *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST sp. zstep.
    apply evt_done. unfold hput_tail_post. do 10 eexists.
    split; [reflexivity|].
    split. { subst hA. exact MU. }
    split; [exact WM|]. split; [assumption|]. split; [| exact ST].
    assert (HL' : length (hput_list (mv_h vv) (Z.to_nat slot) (kind, p, n)) = NHANDLES) by (rewrite hput_list_length; [exact HL | lia]).
    lazymatch goal with |- VAT _ ?mx _ _ => apply (proj2 (VAT_hsplit psegs mx vA (set_h vv (hput_list (mv_h vv) (Z.to_nat slot) (kind, p, n))) HL')) end.
    cbn [mv_h set_h]. rewrite SPLIT, <- LPRE, hput_list_at.
    split; [| split].
    - eapply rw_cells_transport; [exact VLO | exact MU | exact WM | cbn; lia].
    - apply (proj2 (hcells_split3 psegs _ (vA + 192) pre (kind, p, n) post)). rewrite LPRE, Z2Nat.id, <- EhA by lia. split; [| split].
      + eapply rw_cells_transport; [exact VPRE | exact MU | exact WM | cbn; rewrite hcells_size, LPRE, Nat2Z.inj_mul, Z2Nat.id by lia; cbn; lia].
      + unfold hcell. match goal with H : rw_cells _ _ hA _ |- _ => exact H end.
      + eapply rw_cells_transport; [exact VPOST | exact MU | exact WM | cbn; lia].
    - eapply rw_cells_transport; [exact VHI | exact MU | exact WM | cbn; lia].
  Qed.
End Tail.

(* ================================================================= *)
(** ** the head: entry .. dsl_hclear, as a CPS segment with the kill exits open *)
(* ================================================================= *)
Section Head.
  Variables (x1 x3 x4 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
            (F : bvmap 5 word) (fc : bv 32) (sp vA : Z) (v : vmc) (payload : list byte) (kind p n lo : Z) (m : word -> option byte).
  Hypothesis PRE : u8_pre vA v payload.
  Hypothesis HK : 0 <= kind < 2^31.
  Hypothesis Hp : zu64 p.
  Hypothesis Hn : zu64 n.
  Hypothesis LO : lo + 48 <= sp.
  Hypothesis SEPV : sp <= vA.
  Hypothesis SEPP : mv_prog v + mv_prog_len v <= lo.

  Definition hput_slot : Z := (u8_val v payload) mod 16.
  Definition hput_v1 : vmc := set_pc v (u8_pc v).
  (** the record dsl_hput leaves (whatever the victim was) *)
  Definition hput_vmc : vmc := set_h hput_v1 (hput_list (mv_h v) (Z.to_nat hput_slot) (kind, p, n)).

  Lemma hput_slot_range : 0 <= hput_slot < 16.
  Proof. unfold hput_slot. apply Z.mod_pos_bound. lia. Qed.

  Lemma dsl_hput_seg : forall (Q : machine_state -> Prop) (k0 p0 n0 : Z) (x11 x12 x13 : word),
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) payload -> mem_inv psegs m -> stk psegs m lo sp ->
    nth_error (mv_h v) (Z.to_nat hput_slot) = Some (k0, p0, n0) ->
    (* the return continuation: no destructor ran (slot empty, or a kind without one) *)
    (k0 <> 3 -> k0 <> 4 -> forall (m' : word -> option byte) (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 : word),
       VAT psegs m' vA hput_vmc -> u8ro psegs m' (mv_prog v) payload -> mem_inv psegs m' -> stk psegs m' lo sp ->
       munch [(vA + 16, vA + 24); (vA + 192 + 24 * hput_slot, vA + 192 + 24 * hput_slot + 24); (sp - 48, sp)] m m' -> wmono psegs m m' ->
       evt psegs Q (MS (mkR y1 (Z_to_bv 64 sp) x3 x4 y5 y6 y7 x8 x9 y10 y11 y12 y13 y14 y15 y16 y17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                        F (ret_pc x1) fc None m' (seg_rom psegs))) ->
    (* the K_DEF exit: at deflateEnd's entry, slot cleared, a0 = the victim, ra = dsl_hput+0x40, dsl_hput's frame live *)
    (k0 = 3 -> forall (m' : word -> option byte) (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 : word),
       VAT psegs m' vA (set_h hput_v1 (hclear_list (mv_h v) (Z.to_nat hput_slot))) -> u8ro psegs m' (mv_prog v) payload -> mem_inv psegs m' ->
       stk psegs m' lo (sp + -48) -> rw_cells psegs m' (sp + -48) [C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] ->
       munch [(vA + 16, vA + 24); (vA + 192 + 24 * hput_slot, vA + 192 + 24 * hput_slot + 24); (sp - 48, sp)] m m' -> wmono psegs m m' ->
       evt psegs Q (MS (mkR (Z_to_bv 64 U_HPUT_RET) (Z_to_bv 64 (sp + -48)) x3 x4 y5 y6 y7 (Z_to_bv 64 n) (Z_to_bv 64 p) (Z_to_bv 64 p0) y11 y12 y13 y14 y15 y16 y17
                             (Z_to_bv 64 kind) (Z_to_bv 64 vA) (Z_to_bv 64 hput_slot) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                        F (Z_to_bv 64 U_DEFLATE_END) fc None m' (seg_rom psegs))) ->
    (* the K_INF exit: at inflateEnd's entry *)
    (k0 = 4 -> forall (m' : word -> option byte) (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 : word),
       VAT psegs m' vA (set_h hput_v1 (hclear_list (mv_h v) (Z.to_nat hput_slot))) -> u8ro psegs m' (mv_prog v) payload -> mem_inv psegs m' ->
       stk psegs m' lo (sp + -48) -> rw_cells psegs m' (sp + -48) [C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] ->
       munch [(vA + 16, vA + 24); (vA + 192 + 24 * hput_slot, vA + 192 + 24 * hput_slot + 24); (sp - 48, sp)] m m' -> wmono psegs m m' ->
       evt psegs Q (MS (mkR (Z_to_bv 64 U_HPUT_RET) (Z_to_bv 64 (sp + -48)) x3 x4 y5 y6 y7 (Z_to_bv 64 n) (Z_to_bv 64 p) (Z_to_bv 64 p0) y11 y12 y13 y14 y15 y16 y17
                             (Z_to_bv 64 kind) (Z_to_bv 64 vA) (Z_to_bv 64 hput_slot) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                        F (Z_to_bv 64 U_INFLATE_END) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 kind) (Z_to_bv 64 p) (Z_to_bv 64 n) x14 x15 x16 x17 x18 x19 x20
               x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 U_DSL_HPUT) fc None m (seg_rom psegs)).
  Proof.
    intros Q k0 p0 n0 x11 x12 x13 V PB MI ST NTH KR K3 K4.
    pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *. unfold zu64 in Hp, Hn.
    pose proof (wf_h_len v WF) as HL. pose proof (wf_pc v WF) as Rpc. pose proof (wf_prog_len v WF) as Rpl. pose proof (wf_prog v WF) as Rpg.
    pose proof (wf_frame_end v WF) as Rfe. unfold zu64 in Rpc, Rpl, Rpg, Rfe.
    pose proof (bytes_at_bound _ _ _ _ PB) as PBB. pose proof hput_slot_range as SR.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (SPR : 0 <= sp <= 2^64) by (destruct ST as (? & ? & _); lia).
    pose proof (munch_refl [(vA + 16, vA + 24); (vA + 192 + 24 * hput_slot, vA + 192 + 24 * hput_slot + 24); (sp - 48, sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    unfold U_DSL_HPUT.
    (* prologue ; s0 = n ; s1 = p ; s2 = kind ; s3 = V ; jal u8 *)
    zstep. carve_frame 48%nat ST. zstep. zstep. zstep. zstep. zstep. zstep.
    zstep. zstep. zstep. zstep. zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => assert (V1 : VAT psegs mx vA v) by (vat_close; exact V) end. clear V.
    call (dsl_u8_spec vA v payload); [exact V1| exact PB| exact MI| exact PRE|].
    clear V1. rename PC into V. clear POST. rename MI0 into MI.
    pose proof (u8_val_range v payload) as BR.
    (* s4 = a0 & 15 ; a0 = V ; a1 = s4 ; jal dsl_hclear *)
    zstep. change 15 with (Z.ones 4). rewrite Z.land_ones by lia. change (2 ^ 4) with 16. fold hput_slot.
    zstep. zstep. zstep.
    (* the frame and the payload survive anything that only touches the slot cell *)
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => set (mc := mx) in * end.
    assert (CARRY : forall m', munch [(vA + VH_OFF + 24 * hput_slot, vA + VH_OFF + 24 * hput_slot + 24)] mc m' -> wmono psegs mc m' ->
              rw_cells psegs m' (sp + -48) [C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] /\ stk psegs m' lo (sp + -48) /\ u8ro psegs m' (mv_prog v) payload
              /\ munch [(vA + 16, vA + 24); (vA + 192 + 24 * hput_slot, vA + 192 + 24 * hput_slot + 24); (sp - 48, sp)] m m' /\ wmono psegs m m').
    { intros m' MU' WM'. unfold VH_OFF in MU'. split; [| split; [| split; [| split]]].
      - eapply rw_cells_transport; [exact FR | exact MU' | exact WM' | cbn; lia].
      - eapply stk_transport_disjoint; [exact ST | exact MU' | exact WM' | cbn; lia].
      - eapply u8ro_transport; [exact PB | exact MU' | cbn; lia].
      - eapply munch_trans; [exact MU|]. eapply munch_weaken; [| exact MU']. unfold sub_fp. intros a Ha. cbn [outside] in Ha |- *. lia.
      - eapply wmono_trans; [exact WM | exact WM']. }
    assert (CARRY2 : forall ma mb, munch [(vA + 16, vA + 24); (vA + 192 + 24 * hput_slot, vA + 192 + 24 * hput_slot + 24); (sp - 48, sp)] m ma -> wmono psegs m ma ->
              munch [(vA + 192 + 24 * hput_slot, vA + 192 + 24 * hput_slot + 24); (sp - 48, sp)] ma mb -> wmono psegs ma mb -> u8ro psegs ma (mv_prog v) payload ->
              u8ro psegs mb (mv_prog v) payload
              /\ munch [(vA + 16, vA + 24); (vA + 192 + 24 * hput_slot, vA + 192 + 24 * hput_slot + 24); (sp - 48, sp)] m mb /\ wmono psegs m mb).
    { intros ma mb MU1 WM1 MU' WM' PB1. split; [| split].
      - eapply u8ro_transport; [exact PB1 | exact MU' | cbn; lia].
      - eapply munch_trans; [exact MU1|]. eapply munch_weaken; [| exact MU']. unfold sub_fp. intros a Ha. cbn [outside] in Ha |- *. lia.
      - eapply wmono_trans; [exact WM1 | exact WM']. }
    eapply (dsl_hclear_seg Q vA hput_slot hput_v1 k0 p0 n0 mc); try eassumption; try lia.
    all: try (unfold hput_v1; apply u8_wf; [exact WF | lia]).
    all: try exact NTH.
    - (* exit 1: the slot was empty *)
      intros K0 y10 y11 y12.
      replace (ret_pc (Z_to_bv 64 (addr! (AddrU.f_dsl_hput + 0x40)))) with (Z_to_bv 64 (addr! (AddrU.f_dsl_hput + 0x40))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
      eapply evt_cut.
      { eapply (dsl_hput_tail sp vA hput_v1 hput_slot kind p n lo mc); try eassumption; try lia.
        unfold hput_v1. apply u8_wf; [exact WF | lia]. }
      cbv beta. intros ms' P. unfold hput_tail_post in P.
      destruct P as (z5 & z6 & z7 & z10 & z11 & z12 & z13 & z14 & z15 & m' & -> & MU' & WM' & MI' & V' & ST').
      destruct (CARRY2 mc m' MU WM MU' WM' PB) as (PB' & MU2 & WM2).
      eapply (KR ltac:(lia) ltac:(lia)); [| exact PB' | exact MI' | exact ST' | exact MU2 | exact WM2].
      unfold hput_vmc, hput_v1 in *. cbn [mv_h set_pc] in V'. exact V'.
    - (* exit 2: a kind without destructor: slot cleared, then the tail *)
      intros K1 K3' K4' m' y11 y12 y13 V' MU' WM' MI'.
      destruct (CARRY m' MU' WM') as (FR' & ST' & PB' & MU2 & WM2).
      replace (ret_pc (Z_to_bv 64 (addr! (AddrU.f_dsl_hput + 0x40)))) with (Z_to_bv 64 (addr! (AddrU.f_dsl_hput + 0x40))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
      assert (WF2 : vmc_wf (set_h hput_v1 (hclear_list (mv_h v) (Z.to_nat hput_slot)))).
      { apply set_h_wf; [unfold hput_v1; apply u8_wf; [exact WF | lia] | rewrite hclear_list_length; [exact HL | rewrite HL; unfold NHANDLES; lia] | apply hclear_list_wf; exact (wf_h v WF)]. }
      eapply evt_cut.
      { eapply (dsl_hput_tail sp vA _ hput_slot kind p n lo m'); try eassumption; try lia. }
      cbv beta. intros ms' P. unfold hput_tail_post in P.
      destruct P as (z5 & z6 & z7 & z10 & z11' & z12' & z13' & z14 & z15 & m'' & -> & MU'' & WM'' & MI'' & V'' & ST'').
      destruct (CARRY2 m' m'' MU2 WM2 MU'' WM'' PB') as (PB'' & MU3 & WM3).
      eapply (KR K3' K4'); [| exact PB'' | exact MI'' | exact ST'' | exact MU3 | exact WM3].
      unfold hput_vmc, hput_v1 in *. cbn [mv_h set_pc set_h] in V''. rewrite hput_after_hclear in V'' by (rewrite HL; unfold NHANDLES; lia). exact V''.
    - (* exit 3: K_DEF *)
      intros E3 m' y11 y12 y13 V' MU' WM' MI'. destruct (CARRY m' MU' WM') as (FR' & ST' & PB' & MU2 & WM2).
      eapply (K3 E3 m'); try eassumption.
    - (* exit 4: K_INF *)
      intros E4 m' y11 y12 y13 V' MU' WM' MI'. destruct (CARRY m' MU' WM') as (FR' & ST' & PB' & MU2 & WM2).
      eapply (K4 E4 m'); try eassumption.
  Qed.
End Head.
