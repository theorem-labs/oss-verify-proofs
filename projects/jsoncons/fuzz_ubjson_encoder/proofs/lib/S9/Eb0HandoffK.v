(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3: the SIGPIPE disposition as a launch variable; the new launch (process input, auxv, group id, exec file name); the reserved-range ledger; taken in part from projects/jsoncons/fuzz_bigint/proofs/lib/Bo0HandoffK.v, lines 19-20, 43-57, 74, 95. *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib Require BvWfKernel.

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Instr.
From OSSVerify.jsoncons.fuzz_ubjson_encoder.images Require Import AsanUbsan.
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib Require Import S8.AsanAcct.
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib Require Import S8.PropExec S8.AgentLib.
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib Require Import BackingAlgebra.
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib Require Import S8.AsanPlacement.
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib Require Import AsanCeil.
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib Require Import S8.AxSymExec3K S8.AxSymExec3SoundK S8.AxSymRun3K S8.AsanPlanCoreK S8.AsanPlanK S8.AsanPlanSoundK S8.AsanInitK S9.Eb0DefsK S9.Eb0PlanImagesK S8.HandoffBridgeK S8.HandoffLedgerK S8.HandoffBInvK S8.ArtRuns S8.ArtBridge.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import AxSymExec3K.AX2K AxSymExec3SoundK.AX2SK AsanPlanK.APK AsanPlanSoundK.APSK.
Open Scope Z_scope.

Definition M_KSPACE : amap := {| am_base := EMd M_MUL (ELit 4096) (EVar 228); am_len := ELit 0x2000011000; am_kind := KRW |}.
Definition M_PTRARR : amap := {| am_base := EMd M_MUL (ELit 4096) (EVar 254); am_len := ELit 0x800000; am_kind := KNONELAZY |}.
Definition RESm0 : list amap := [M_KSPACE; M_PTRARR].

Definition as0_chk (cs : acs) : bool :=
  (no_fog (a_maps cs) && hops_in_maps (a_maps cs) (a_hna cs) && hops_in_maps (a_maps cs) (a_hlz cs)
   && forallb (vis_sh_wr ASAN0 (kn cs)) (a_vis cs) && forallb (vis_off_band (kn cs)) (a_vis cs ++ a_ghost cs)
   && existsb (amap_eqb M_LOW) (a_maps cs) && existsb (amap_eqb M_GAP) (a_maps cs) && existsb (amap_eqb M_HIGH) (a_maps cs)
   && forallb (fun m => existsb (amap_eqb m) (a_maps cs)) RESm0
   && forallb (fun m => match xlo (kn cs) (am_base m) with Some lo => Z.ltb 0 lo | None => false end) RESm0)%bool.

Lemma asan0_resv_pos : forall b s, In (b, s) (segments_reserved ASEGS0) -> 0 < bv_unsigned s.
Proof.
  intros b s H. rewrite asan0_res_eq in H.
  destruct H as [H|[H|[H|[H|[]]]]]; injection H as <- <-; rewrite u64_lit by lia; lia.
Qed.

Section As0Handoff.
  Variable sp brk0 : word.
  Variable rdraw : EntryDraw.
  Variable argv envp : list (list byte).
  Variables uid hw : word.
  Variable fs : Fs.Fs.
  (* [AsanInitK]'s [Section Init] is parameterised by the full
     [State.mkProcInput_full] field list, so [SINV0]/[argH0] discharge all
     fifteen of [AsanInitK.inp]'s arguments plus [mbase] and [apc].  Same block
     as the already-migrated [HandoffBridgeK.v:619-629]. *)
  Variable mbase : word.
  Variable stdin : InputStream.
  Variable gid : word.
  Variable groups : list word.
  Variable net : NetQueue.
  Variables nofile sigmask : word.
  Variable abrt : bool.
  Variable ur : InputStream.
  Variable kb : KernelBuild.
  Variable execfn : list byte.
  Variable sdf : bool.
  Variable apc : N.
  Hypothesis Hsp : valid_sp sp.
  Hypothesis Hva : valid_argv argv.
  #[local] Notation SINV := (SINV0 APH0 sp rdraw brk0 mbase argv envp fs stdin uid gid hw groups net nofile sigmask abrt ur kb execfn sdf apc).
  #[local] Notation argH := (argH0 sp rdraw argv envp fs stdin uid gid hw groups net nofile sigmask abrt ur kb execfn sdf).
  #[local] Notation CSOK := (cs_ok ASEGS0 ASAN0 AsanInitK.LIMIT SINV argH fs).
  Let AH := argH0_high sp rdraw argv envp fs stdin uid gid hw groups net nofile sigmask abrt ur kb execfn sdf apc Hsp Hva.

  Variables BUDGET LENMAX KMAX : Z.
  Hypothesis BUD : 0 <= BUDGET /\ 0 <= KMAX /\ 0 <= LENMAX < 2 ^ 62.
  Variable EXTRA : list (Z * Z).
  Hypothesis EXTRA_wf : A_wf EXTRA.

  Variable cs : acs.
  Hypothesis CHK : as0_chk cs = true.
  Hypothesis GAP : AsanCeil.bottomup_floor + LENMAX + (a_totsz cs + BUDGET)
                   + (Z.of_nat (length (segments_reserved ASEGS0) + n_resx ASAN0 + length (a_maps cs)) + KMAX) * (LENMAX + 4095) <= AsanCeil.alloc_ceiling.

  Lemma as0_chk_parts :
    no_fog (a_maps cs) = true /\ hops_in_maps (a_maps cs) (a_hna cs) = true /\ hops_in_maps (a_maps cs) (a_hlz cs) = true
    /\ forallb (vis_sh_wr ASAN0 (kn cs)) (a_vis cs) = true /\ forallb (vis_off_band (kn cs)) (a_vis cs ++ a_ghost cs) = true
    /\ In M_LOW (a_maps cs) /\ In M_GAP (a_maps cs) /\ In M_HIGH (a_maps cs)
    /\ (forall m, In m RESm0 -> In m (a_maps cs))
    /\ (forall m, In m RESm0 -> exists lo, xlo (kn cs) (am_base m) = Some lo /\ 0 < lo).
  Proof.
    unfold as0_chk in CHK. repeat (apply andb_prop in CHK as [CHK ?]).
    repeat split; try assumption; try (apply hl_in_amapb; assumption).
    - intros m Hm. apply hl_in_amapb. exact (proj1 (forallb_forall _ _) H0 m Hm).
    - intros m Hm. pose proof (proj1 (forallb_forall _ _) H m Hm) as Hx. cbn beta in Hx.
      destruct (xlo (kn cs) (am_base m)) as [lo|]; [|discriminate]. exists lo. split; [reflexivity | apply Z.ltb_lt; exact Hx].
  Qed.

  Definition as0_RES (E : env) : list (Z * Z) := RES_of RESm0 E.
  Definition as0_BASE : Z := BASE_of cs EXTRA.
  Definition as0_A0 (E : env) : list (Z * Z) := A0_of ASAN0 cs EXTRA E.

  Theorem as0_bridge_static : forall E R FULL model, CSOK E cs R FULL model ->
    bridge_static ASEGS0 (vm_maps (m_vmmaps model)) (vm_reserved (m_vmmaps model)) (vm_noaccess (m_vmmaps model)) (as0_RES E)
                  (uE E e_sp0 - 8388608) BUDGET LENMAX KMAX.
  Proof.
    intros E R FULL model HC. destruct as0_chk_parts as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10).
    exact (hb_bridge_static ASEGS0 ASAN0 AsanInitK.LIMIT SINV argH fs asan0_in_hull asan0_hull_ok ltac:(cbn; unfold SHB_LO; lia) asan0_res_hull asan0_resv_pos
             cs C1 C6 C7 C8 RESm0 C9 C10 BUDGET LENMAX KMAX BUD GAP E R FULL model HC).
  Qed.

  Theorem as0_binv_main : forall E R FULL model, CSOK E cs R FULL model ->
    BInv ASEGS0 (vm_maps (m_vmmaps model)) (vm_reserved (m_vmmaps model)) (vm_noaccess (m_vmmaps model))
         (uE E e_sp0 - 8388608) as0_BASE BUDGET [] (as0_A0 E) FULL model.
  Proof.
    intros E R FULL model HC. destruct as0_chk_parts as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10).
    exact (hb_binv_main ASEGS0 ASAN0 AsanInitK.LIMIT SINV argH fs asan0_in_hull asan0_hull_ok asan0_shadow_ok AH ltac:(cbn; unfold SHB_LO; lia)
             cs C1 C2 C3 C4 C5 C6 C8 BUDGET LENMAX KMAX BUD EXTRA EXTRA_wf (@eq_refl Z source_alloc_limit) E R FULL model HC).
  Qed.
End As0Handoff.
