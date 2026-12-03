(*                      (              writer;                    /        /       ; TOP PATH: I3's FS_KI -> ASpMachI3's KI_I): D17b/DUAU/Tr2/Zi/ZiKillA1.v =
   11-15 BOTH ROUTE (                         ; the relabel of the DUA r2 text wrote the ASan frame form aieA_frame .. x22, against the placed AU              's `CB 8 jk` form): port_r4 +             + retarget_r5 +             (                  bundle) of the unreplayed Both text                                                                   md5                                  (replay guard:   , 5 patterns). PER-FUNCTION DIS COMPARE AU r2 pin twin vs the 11-15 Both asan-ubsan build (                                    ): inflateEnd EQUAL up to addresses (536 bytes, 134 instructions; the 1 differing instruction reads the .got slot of __asan_shadow_memory_dynamic_address on both), fa_zfree_hook EQUAL; fa_zalloc_hook differs but is not walked here. The stream's zalloc / zfree VALUES: the AU new_stream stores fa_zalloc_hook+0 (new_stream+0x48..+0x5c) and fa_zfree_hook+0 (new_stream+0x74..+0x84), each gated by the fa_ready byte, i.e. AddrAU.f_fa_zalloc_hook / AddrAU.f_fa_zfree_hook. Literal scans (                    against the 11-15 Both AddrA): no complement, no LAYOUT literal. port_r4 printed no report; retarget_r5 no FIXED / REVIEW line. It uses A_sdbF.rw_cons / rw_at_eq / rw_of_cell8 / rw_of_cell4 / mapped_sub', held by the AU CUT TWIN                         (   ). *)
(*            (shared C5               , rules                ):                            ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* the both twin of                    the template with its Requires of ASan-bound texts moved under Both (      's converted text         , never built there; taken over by           's seat B). No statement and no number changes: [ki_entryA] gives what the both walk                                reads, the same cells as on ASan; 7176 is                        *)
(* pc-inflate (ASan inflate, inflateEnd's kill, layer 2 part 1,           ): [ki_entryA], what the walk
   (ZiEndA1.iend_walkA) reads, from the slot's representation ZiRepA.srep_infA, the twin of             's
   ZdKillA1.kd_entryA: the state's block and the window's (isk_blocksA, on the twin; SEQ carries the ids and the mode
   to the model state), the cells inflateEnd reads (zsrepA's state / hooks / opaque; isl_scalars' strm, mode and window
   pointer), the legal mode and state check, the z_stream's alignment. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState Inflate InflateIeq.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_hookStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_iendStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_sdbF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdDeflRepA.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

(** SEQ's core tuple keeps the mode and the two block ids (U's ZiKillU.seq_core3) *)
Lemma seq_core3A : forall s s', InflateIeq.SEQ s s' ->
  is_mode s' = is_mode s /\ is_self_blk s' = is_self_blk s /\ is_window_blk s' = is_window_blk s.
Proof. intros s s' (E & _). unfold InflateIeq.icoreq in E. injection E. intros. repeat split; assumption. Qed.

Lemma ki_entryA : forall (m : mem) (bl : list (N * (aptrA * Z))) (LBL : list ablk3) (HA : Z -> option Z) (pv : Z)
    (z : zstrm) (st : inflate_state),
  ZiRepA.srep_infA m (bmapA bl LBL) HA pv z st ->
  exists (kS : ablk3) (W : Z),
    bmapA bl LBL (is_self_blk st) = Some kS /\ ab3_addr kS + 32 + 96 <= ab3_addr kS + ab3_size kS
    /\ match is_window_blk st with
       | Some iW => exists kW, bmapA bl LBL iW = Some kW /\ W = ab3_addr kW + 32
       | None => W = 0
       end
    /\ rw_cells psegs m (pv + 56) (aie_strm (ab3_addr kS + 32) AddrAU.f_fa_zalloc_hook AddrAU.f_fa_zfree_hook 0)
    /\ rw_cells psegs m (ab3_addr kS + 32) [C8 (wz pv); C4 (wz (is_mode st))]
    /\ rw_cells psegs m (ab3_addr kS + 32 + 88) [C8 (wz W)]
    /\ IE_HEAD <= is_mode st <= IE_SYNC /\ Inflate.inflateStateCheck st = false /\ pv mod 8 = 0.
Proof.
  intros m bl LBL HA pv z st (st' & SQ & S & W & h & SAt).
  (* zlib 1.4: the twin's relation is                  ; its SEQ part *)
  destruct (seq_core3A st st' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi.ZiSeqR.seqr_seq _ _ SQ)) as (EMD & ESF & EWB).
  destruct SAt as (ZS & GZ & SC & LENS & WORK & CODES & WIN & RG & BLK & WR & APT & IV & SH).
  destruct ZS as (CST & CZA & CZF & COP & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PV0 & PV8 & PVH).
  unfold ZRepA.HKA_FA in *. cbn [ZRepA.hka_za ZRepA.hka_zf ZRepA.hka_hdr] in *. unfold HOOK_HDR_A in *.
  destruct BLK as ((kS & LS & ES & RS) & GW).
  unfold ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in RS.
  destruct WR as (WRS & _). unfold ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in WRS.
  pose proof IV as (S16 & SIH & S47 & SAM & _).
  unfold ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in S47, SAM.
  destruct RG as (MR & _). unfold HEAD, SYNC in MR.
  rewrite ESF in LS. rewrite EWB in GW. rewrite EMD in MR.
  assert (MS : MemRel.mapped m S 7176) by (apply ZdDeflRepA.mapped_of_wr_atA; [exact WRS | right; exact SIH]).
  pose proof (ISLayout.isl_strm _ _ _ _ _ _ _ SC) as C0.
  pose proof (ISLayout.isl_mode _ _ _ _ _ _ _ SC) as C8.
  pose proof (ISLayout.isl_window _ _ _ _ _ _ _ SC) as C72.
  cbn [ISLayout.q_strm ISLayout.q_window is_mode iset_head] in C0, C8, C72. rewrite EMD in C8.
  assert (SB : 0 <= S /\ S + 7176 <= 2 ^ 47) by (unfold amem_rng, SHB, HIGHMEM_LO in SAM; lia).
  exists kS, W.
  split; [exact LS|]. unfold ab3_addr, ab3_size. split; [lia|].
  split.
  { destruct (is_window_blk st) as [iW|]; cbn [ZRepA.ogrant_atA] in GW; [| exact GW].
    destruct GW as (kW & LW & EW' & _). exists kW. split; [exact LW| unfold ab3_addr; exact EW']. }
  rewrite <- ES.
  split.
  { unfold aie_strm.
    apply A_sdbF.rw_cons; [exact CST|]. cbn [csize].
    apply A_sdbF.rw_cons; [eapply A_sdbF.rw_at_eq; [| exact CZA]; lia|]. cbn [csize].
    apply A_sdbF.rw_cons; [eapply A_sdbF.rw_at_eq; [| exact CZF]; lia|]. cbn [csize].
    eapply A_sdbF.rw_at_eq; [| exact COP]; lia. }
  split.
  { apply A_sdbF.rw_cons.
    - rewrite <- (Z.add_0_r S) at 1.
      apply A_sdbF.rw_of_cell8; [exact C0 | eapply A_sdbF.mapped_sub'; [exact MS | lia | lia] | lia | lia].
    - cbn [csize]. eapply A_sdbF.rw_at_eq; [| apply A_sdbF.rw_of_cell4;
        [exact C8 | eapply A_sdbF.mapped_sub'; [exact MS | lia | lia] | lia | lia]]; lia. }
  split; [apply A_sdbF.rw_of_cell8; [exact C72 | eapply A_sdbF.mapped_sub'; [exact MS | lia | lia] | lia | lia]|].
  split; [unfold IE_HEAD, IE_SYNC; lia|].
  split; [| exact PV8].
  unfold Inflate.inflateStateCheck. unfold HEAD, SYNC. apply orb_false_iff. split; apply Z.ltb_ge; lia.
Qed.
