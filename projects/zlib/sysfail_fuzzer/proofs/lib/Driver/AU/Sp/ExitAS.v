(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Driver.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit DeflPremA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import SysStepF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ExitKitSAU.

Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Notation mem := (word -> option byte).

Ltac xbr := first [ if_true | if_false
                  | let B := fresh "Br" in brF_t B; clear B
                  | let B := fresh "Br" in brF_f B; clear B ].

Ltac znorm1 :=
  match goal with
  | |- context [bv_swrap 32 ?e] =>
      let v := eval vm_compute in (bv_swrap 32 e) in is_Zlit v; change (bv_swrap 32 e) with v in *
  | H : context [bv_swrap 32 ?e] |- _ =>
      let v := eval vm_compute in (bv_swrap 32 e) in is_Zlit v; change (bv_swrap 32 e) with v in *
  end.
Ltac xstep := zstep; repeat znorm1; try xbr.
Ltac at_pc p := lazymatch goal with |- evtF _ _ _ (MS _ _ (Z_to_bv 64 ?q) _ _ _ _) => constr_eq q p end.
Ltac steps_to p := let p' := eval vm_compute in p in repeat (tryif at_pc p' then fail else xstep).





Lemma image_bytes_nthSAU : forall segs n A bs, image_bytes segs A n = Some bs ->
  forall i, (i < n)%nat -> seg_rom segs (wa (A + Z.of_nat i)) = nth_error bs i.
Proof.
  intros segs. induction n as [|n IH]; intros A bs H i Hi; [lia|].
  cbn in H. destruct (seg_rom segs (wa A)) as [b|] eqn:E; [|discriminate].
  destruct (image_bytes segs (A + 1) n) as [bs'|] eqn:E2; [|discriminate].
  injection H as <-. destruct i as [|i].
  - cbn. rewrite Z.add_0_r. exact E.
  - cbn [nth_error]. replace (A + Z.of_nat (S i)) with (A + 1 + Z.of_nat i) by lia. apply IH; [exact E2| lia].
Qed.

Lemma ro_cells_relroSAU : forall (m : mem) A cs, DeflPremA.relro_noneA m ->
  ABase.ARELRO_LO <= A -> A + Z.of_nat (cells_size cs) <= ABase.ARELRO_HI -> cells_wf cs ->
  option_map (map bv_unsigned) (image_bytes psegsAUS A (cells_size cs)) = Some (map bv_unsigned (cells_bytes cs)) ->
  ro_cells psegsAUS m A cs.
Proof.
  intros m A cs HR HLO HHI WF HIMG.
  destruct (image_bytes psegsAUS A (cells_size cs)) as [ibs|] eqn:EI; [|discriminate].
  cbn in HIMG. injection HIMG as HM.
  assert (INJ : forall l1 l2 : list byte, map bv_unsigned l1 = map bv_unsigned l2 -> l1 = l2).
  { induction l1 as [|x l1 IH]; intros [|y l2]; cbn; intros E; try discriminate; [reflexivity|].
    injection E as E1 E2. f_equal; [apply bv_eq; exact E1| apply IH; exact E2]. }
  apply INJ in HM. subst ibs.
  pose proof (cells_bytes_length cs WF) as LEN.
  unfold DeflPremA.relro_noneA in HR. unfold ABase.ARELRO_LO, ABase.ARELRO_HI in *.
  unfold ro_cells, cells_at, bytes_at. split; [exact WF|]. split; [lia|]. split; [rewrite LEN; lia|].
  intros i Hi. rewrite LEN in Hi. unfold mrd.
  rewrite (HR (A + Z.of_nat i)) by lia.
  exact (image_bytes_nthSAU psegsAUS _ _ _ EI i Hi).
Qed.

Definition fini_arrSAU : list cell :=
  map (fun a => C8 (Z_to_bv 64 a)) (EX_DTORS_SAU ++ [AddrAUS.f___do_fini]).

Section Relro. Context {rc : runConstT}.
  Lemma exit_relroSAU : forall m, DeflPremA.relro_noneA m ->
    ro_cells psegsAUS m AddrAUS.a___libc_exit_fini_1 [C8 (Z_to_bv 64 AddrAUS.d__ZL7preinit); C8 (Z_to_bv 64 AddrAUS.sec_fini_array_lo)]
    /\ ro_cells psegsAUS m AddrAUS.sec_fini_array_lo fini_arrSAU
    /\ ro_cells psegsAUS m AddrAUS.a___do_fini_1 [C8 (Z_to_bv 64 AddrAUS.f___cxa_finalize); C8 z64]
    /\ ro_cells psegsAUS m AddrAUS.a_dsl__asan__module_dtor_1 [C8 (Z_to_bv 64 EX_GLOBALS); C8 (Z_to_bv 64 (EX_GLOBALS + 64 * EX_NGLOBALS))].
Proof.
  intros m HR.
  assert (K : forall A cs, ABase.ARELRO_LO <= A -> A + Z.of_nat (cells_size cs) <= ABase.ARELRO_HI -> cells_wf cs ->
      option_map (map bv_unsigned) (image_bytes psegsAUS A (cells_size cs)) = Some (map bv_unsigned (cells_bytes cs)) ->
      ro_cells psegsAUS m A cs) by (intros A cs H1 H2 H3 H4; exact (ro_cells_relroSAU m A cs HR H1 H2 H3 H4)).
  split; [|split; [|split]]; apply K;
    first [vm_compute; reflexivity | vm_compute; exact I | vm_compute; congruence | cbn; repeat constructor].
Qed.
End Relro.


Definition foe_postSAU (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegsAUS)
    /\ munch [(bv_unsigned sp - 48, bv_unsigned sp); (EX_ATX, EX_ATX + 24)] m m' /\ wmono psegsAUS m m' /\ mem_inv psegsAUS m'
    /\ stk psegsAUS m' lo (bv_unsigned sp).

Section Foe. Context {rc : runConstT}.
  Lemma funcs_on_exitSAU : forall RNG (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z),
    stk psegsAUS m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 48 -> AddrAUS.img_hi <= lo ->
    atx_cellsSAU m -> rw_cells psegsAUS m EX_NEEDLOCKS [C1 (Z_to_bv 8 0)] -> rw_cells psegsAUS m EX_COV [C1 (Z_to_bv 8 0)] ->
    mem_inv psegsAUS m ->
    rng RNG lo (bv_unsigned sp - lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    evtF psegsAUS RNG (foe_postSAU ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAUS.f___funcs_on_exit) fc None m (seg_rom psegsAUS)).
Proof.
  intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo
    ST LO LOLO ATX NL COV MI FSTK FIMG.
  destruct ATX as (A1 & A2 & A3 & A4 & A5).
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  pose proof (munch_refl [(bv_unsigned sp - 48, bv_unsigned sp); (EX_ATX, EX_ATX + 24)] m) as MU.
  pose proof (wmono_refl psegsAUS m) as WM.
  xstep. carve_frame 48%nat ST.
  steps_to (AddrAUS.f___funcs_on_exit + 0x2c).
  steps_to (AddrAUS.f___funcs_on_exit + 0x74).
  steps_to (AddrAUS.f___funcs_on_exit + 0x80).
  steps_to (AddrAUS.f___funcs_on_exit + 0x88).
  steps_to (AddrAUS.f___funcs_on_exit + 0xc4).
  release_frame FR ST (bv_unsigned sp).
  xstep. xstep. xstep. xstep.
  finish.
Qed.
End Foe.

Definition ret_postSAU (W : list (Z * Z)) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word)
    (fc : bv 32) (lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegsAUS)
    /\ munch W m m' /\ wmono psegsAUS m m' /\ mem_inv psegsAUS m' /\ stk psegsAUS m' lo (bv_unsigned sp).

Section DoFini. Context {rc : runConstT}.
  Lemma do_finiSAU : forall RNG (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z) (dso : word),
    stk psegsAUS m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 16 -> AddrAUS.img_hi <= lo ->
    rw_cells psegsAUS m EX_FIN [C1 (Z_to_bv 8 0)] -> rw_cells psegsAUS m EX_DSO [C8 dso] ->
    DeflPremA.relro_noneA m -> mem_inv psegsAUS m ->
    rng RNG lo (bv_unsigned sp - lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    evtF psegsAUS RNG
      (ret_postSAU [(bv_unsigned sp - 16, bv_unsigned sp); (EX_FIN, EX_FIN + 1)]
                 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAUS.f___do_fini) fc None m (seg_rom psegsAUS)).
Proof.
  intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo dso
    ST LO LOLO FIN DSO HR MI FSTK FIMG.
  destruct (exit_relroSAU m HR) as (_ & _ & GD & _).
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp); (EX_FIN, EX_FIN + 1)] m) as MU.
  pose proof (wmono_refl psegsAUS m) as WM.
  xstep. carve_frame 16%nat ST. steps_to (AddrAUS.f___do_fini + 0x8c).
  release_frame FR ST (bv_unsigned sp). xstep.
  finish.
Qed.
End DoFini.

Section DtorEarly. Context {rc : runConstT}.

  Definition dtor_early_stmtSAU (D : Z) : Prop :=
      forall RNG (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
        (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z),
      stk psegsAUS m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 32 -> AddrAUS.img_hi <= lo ->
      rw_cells psegsAUS m EX_GREG [C8 z64] -> DeflPremA.relro_noneA m -> mem_inv psegsAUS m ->
      rng RNG lo (bv_unsigned sp - lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
      evtF psegsAUS RNG
        (ret_postSAU [(bv_unsigned sp - 32, bv_unsigned sp)] ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 D) fc None m (seg_rom psegsAUS)).
  Lemma dtor_early_dslSAU : dtor_early_stmtSAU AddrAUS.f_dsl__asan__module_dtor.
  Proof.
    intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo
      ST LO LOLO GREG HR MI FSTK FIMG.
    destruct (exit_relroSAU m HR) as (_ & _ & _ & GG).
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    xstep. carve_frame 16%nat ST. steps_to (AddrAUS.f___asan_unregister_elf_globals + 0).
    xstep. carve_frame 16%nat ST. steps_to (AddrAUS.f___asan_unregister_elf_globals + 0x48).
    release_frame FR0 ST (bv_unsigned sp - 16). xstep. xstep. xstep.
    release_frame FR ST (bv_unsigned sp). xstep.
    finish.
  Qed.
  Lemma dtor_early_compressSAU : dtor_early_stmtSAU AddrAUS.f_compress__asan__module_dtor.
  Proof.
    intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo
      ST LO LOLO GREG HR MI FSTK FIMG.
    destruct (exit_relroSAU m HR) as (_ & _ & _ & GG).
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    xstep. carve_frame 16%nat ST. steps_to (AddrAUS.f___asan_unregister_elf_globals + 0).
    xstep. carve_frame 16%nat ST. steps_to (AddrAUS.f___asan_unregister_elf_globals + 0x48).
    release_frame FR0 ST (bv_unsigned sp - 16). xstep. xstep. xstep.
    release_frame FR ST (bv_unsigned sp). xstep.
    finish.
  Qed.
  Lemma dtor_early_crc32SAU : dtor_early_stmtSAU AddrAUS.f_crc32__asan__module_dtor.
  Proof.
    intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo
      ST LO LOLO GREG HR MI FSTK FIMG.
    destruct (exit_relroSAU m HR) as (_ & _ & _ & GG).
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    xstep. carve_frame 16%nat ST. steps_to (AddrAUS.f___asan_unregister_elf_globals + 0).
    xstep. carve_frame 16%nat ST. steps_to (AddrAUS.f___asan_unregister_elf_globals + 0x48).
    release_frame FR0 ST (bv_unsigned sp - 16). xstep. xstep. xstep.
    release_frame FR ST (bv_unsigned sp). xstep.
    finish.
  Qed.
  Lemma dtor_early_deflateSAU : dtor_early_stmtSAU AddrAUS.f_deflate__asan__module_dtor.
  Proof.
    intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo
      ST LO LOLO GREG HR MI FSTK FIMG.
    destruct (exit_relroSAU m HR) as (_ & _ & _ & GG).
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    xstep. carve_frame 16%nat ST. steps_to (AddrAUS.f___asan_unregister_elf_globals + 0).
    xstep. carve_frame 16%nat ST. steps_to (AddrAUS.f___asan_unregister_elf_globals + 0x48).
    release_frame FR0 ST (bv_unsigned sp - 16). xstep. xstep. xstep.
    release_frame FR ST (bv_unsigned sp). xstep.
    finish.
  Qed.
  Lemma dtor_early_gzlibSAU : dtor_early_stmtSAU AddrAUS.f_gzlib__asan__module_dtor.
  Proof.
    intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo
      ST LO LOLO GREG HR MI FSTK FIMG.
    destruct (exit_relroSAU m HR) as (_ & _ & _ & GG).
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    xstep. carve_frame 16%nat ST. steps_to (AddrAUS.f___asan_unregister_elf_globals + 0).
    xstep. carve_frame 16%nat ST. steps_to (AddrAUS.f___asan_unregister_elf_globals + 0x48).
    release_frame FR0 ST (bv_unsigned sp - 16). xstep. xstep. xstep.
    release_frame FR ST (bv_unsigned sp). xstep.
    finish.
  Qed.
  Lemma dtor_early_gzreadSAU : dtor_early_stmtSAU AddrAUS.f_gzread__asan__module_dtor.
  Proof.
    intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo
      ST LO LOLO GREG HR MI FSTK FIMG.
    destruct (exit_relroSAU m HR) as (_ & _ & _ & GG).
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    xstep. carve_frame 16%nat ST. steps_to (AddrAUS.f___asan_unregister_elf_globals + 0).
    xstep. carve_frame 16%nat ST. steps_to (AddrAUS.f___asan_unregister_elf_globals + 0x48).
    release_frame FR0 ST (bv_unsigned sp - 16). xstep. xstep. xstep.
    release_frame FR ST (bv_unsigned sp). xstep.
    finish.
  Qed.
  Lemma dtor_early_gzwriteSAU : dtor_early_stmtSAU AddrAUS.f_gzwrite__asan__module_dtor.
  Proof.
    intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo
      ST LO LOLO GREG HR MI FSTK FIMG.
    destruct (exit_relroSAU m HR) as (_ & _ & _ & GG).
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    xstep. carve_frame 16%nat ST. steps_to (AddrAUS.f___asan_unregister_elf_globals + 0).
    xstep. carve_frame 16%nat ST. steps_to (AddrAUS.f___asan_unregister_elf_globals + 0x48).
    release_frame FR0 ST (bv_unsigned sp - 16). xstep. xstep. xstep.
    release_frame FR ST (bv_unsigned sp). xstep.
    finish.
  Qed.
  Lemma dtor_early_inflateSAU : dtor_early_stmtSAU AddrAUS.f_inflate__asan__module_dtor.
  Proof.
    intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo
      ST LO LOLO GREG HR MI FSTK FIMG.
    destruct (exit_relroSAU m HR) as (_ & _ & _ & GG).
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    xstep. carve_frame 16%nat ST. steps_to (AddrAUS.f___asan_unregister_elf_globals + 0).
    xstep. carve_frame 16%nat ST. steps_to (AddrAUS.f___asan_unregister_elf_globals + 0x48).
    release_frame FR0 ST (bv_unsigned sp - 16). xstep. xstep. xstep.
    release_frame FR ST (bv_unsigned sp). xstep.
    finish.
  Qed.
  Lemma dtor_early_infbackSAU : dtor_early_stmtSAU AddrAUS.f_infback__asan__module_dtor.
  Proof.
    intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo
      ST LO LOLO GREG HR MI FSTK FIMG.
    destruct (exit_relroSAU m HR) as (_ & _ & _ & GG).
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    xstep. carve_frame 16%nat ST. steps_to (AddrAUS.f___asan_unregister_elf_globals + 0).
    xstep. carve_frame 16%nat ST. steps_to (AddrAUS.f___asan_unregister_elf_globals + 0x48).
    release_frame FR0 ST (bv_unsigned sp - 16). xstep. xstep. xstep.
    release_frame FR ST (bv_unsigned sp). xstep.
    finish.
  Qed.
  Lemma dtor_early_inftreesSAU : dtor_early_stmtSAU AddrAUS.f_inftrees__asan__module_dtor.
  Proof.
    intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo
      ST LO LOLO GREG HR MI FSTK FIMG.
    destruct (exit_relroSAU m HR) as (_ & _ & _ & GG).
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    xstep. carve_frame 16%nat ST. steps_to (AddrAUS.f___asan_unregister_elf_globals + 0).
    xstep. carve_frame 16%nat ST. steps_to (AddrAUS.f___asan_unregister_elf_globals + 0x48).
    release_frame FR0 ST (bv_unsigned sp - 16). xstep. xstep. xstep.
    release_frame FR ST (bv_unsigned sp). xstep.
    finish.
  Qed.
  Lemma dtor_early_inffastSAU : dtor_early_stmtSAU AddrAUS.f_inffast__asan__module_dtor.
  Proof.
    intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo
      ST LO LOLO GREG HR MI FSTK FIMG.
    destruct (exit_relroSAU m HR) as (_ & _ & _ & GG).
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    xstep. carve_frame 16%nat ST. steps_to (AddrAUS.f___asan_unregister_elf_globals + 0).
    xstep. carve_frame 16%nat ST. steps_to (AddrAUS.f___asan_unregister_elf_globals + 0x48).
    release_frame FR0 ST (bv_unsigned sp - 16). xstep. xstep. xstep.
    release_frame FR ST (bv_unsigned sp). xstep.
    finish.
  Qed.
  Lemma dtor_early_treesSAU : dtor_early_stmtSAU AddrAUS.f_trees__asan__module_dtor.
  Proof.
    intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo
      ST LO LOLO GREG HR MI FSTK FIMG.
    destruct (exit_relroSAU m HR) as (_ & _ & _ & GG).
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    xstep. carve_frame 16%nat ST. steps_to (AddrAUS.f___asan_unregister_elf_globals + 0).
    xstep. carve_frame 16%nat ST. steps_to (AddrAUS.f___asan_unregister_elf_globals + 0x48).
    release_frame FR0 ST (bv_unsigned sp - 16). xstep. xstep. xstep.
    release_frame FR ST (bv_unsigned sp). xstep.
    finish.
  Qed.
  Lemma dtor_early_uncomprSAU : dtor_early_stmtSAU AddrAUS.f_uncompr__asan__module_dtor.
  Proof.
    intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo
      ST LO LOLO GREG HR MI FSTK FIMG.
    destruct (exit_relroSAU m HR) as (_ & _ & _ & GG).
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    xstep. carve_frame 16%nat ST. steps_to (AddrAUS.f___asan_unregister_elf_globals + 0).
    xstep. carve_frame 16%nat ST. steps_to (AddrAUS.f___asan_unregister_elf_globals + 0x48).
    release_frame FR0 ST (bv_unsigned sp - 16). xstep. xstep. xstep.
    release_frame FR ST (bv_unsigned sp). xstep.
    finish.
  Qed.
  Lemma dtor_early_zutilSAU : dtor_early_stmtSAU AddrAUS.f_zutil__asan__module_dtor.
  Proof.
    intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo
      ST LO LOLO GREG HR MI FSTK FIMG.
    destruct (exit_relroSAU m HR) as (_ & _ & _ & GG).
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    xstep. carve_frame 16%nat ST. steps_to (AddrAUS.f___asan_unregister_elf_globals + 0).
    xstep. carve_frame 16%nat ST. steps_to (AddrAUS.f___asan_unregister_elf_globals + 0x48).
    release_frame FR0 ST (bv_unsigned sp - 16). xstep. xstep. xstep.
    release_frame FR ST (bv_unsigned sp). xstep.
    finish.
  Qed.

  Lemma dtor_earlySAU : forall D, In D EX_DTORS_SAU ->
    forall RNG (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z),
    stk psegsAUS m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 32 -> AddrAUS.img_hi <= lo ->
    rw_cells psegsAUS m EX_GREG [C8 z64] -> DeflPremA.relro_noneA m -> mem_inv psegsAUS m ->
    rng RNG lo (bv_unsigned sp - lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    evtF psegsAUS RNG
      (ret_postSAU [(bv_unsigned sp - 32, bv_unsigned sp)] ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 D) fc None m (seg_rom psegsAUS)).
Proof.
  intros D HD. unfold EX_DTORS_SAU in HD. cbn [In] in HD.
  destruct HD as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]]]]]]].
  - exact dtor_early_dslSAU.
  - exact dtor_early_compressSAU.
  - exact dtor_early_crc32SAU.
  - exact dtor_early_deflateSAU.
  - exact dtor_early_gzlibSAU.
  - exact dtor_early_gzreadSAU.
  - exact dtor_early_gzwriteSAU.
  - exact dtor_early_inflateSAU.
  - exact dtor_early_infbackSAU.
  - exact dtor_early_inftreesSAU.
  - exact dtor_early_inffastSAU.
  - exact dtor_early_treesSAU.
  - exact dtor_early_uncomprSAU.
  - exact dtor_early_zutilSAU.
Qed.
End DtorEarly.

Notation UNREG_DEPTH := 1024%Z (only parsing).

Notation IMGSH_LO := (addr! (shadow_of AddrAUS.img_lo)) (only parsing).
Notation IMGSH_HI := (addr! (shadow_of AddrAUS.img_hi)) (only parsing).
Notation UW_SAU := [(IMGSH_LO, IMGSH_HI); (AddrAUS.d___odr_asan_gen_fa_n, AddrAUS.d_tramp_ext); (AddrAUS.d__ZN6__asanL14mu_for_globalsE, AddrAUS.d__ZZN6__asanL14DynInitGlobalsEvE11placeholder)]%Z (only parsing).

Lemma UW_A_shadow : shadow_of AddrAUS.img_lo = IMGSH_LO /\ shadow_of AddrAUS.img_hi = IMGSH_HI.
Proof.
  split; vm_compute; reflexivity.
Qed.

Definition ret_postFSAU (W : list (Z * Z)) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (lo : Z) (m : mem)
    : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F' : bvmap 5 word) (fc' : bv 32) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F' (ret_pc ra) fc' None m' (seg_rom psegsAUS)
    /\ munch W m m' /\ wmono psegsAUS m m' /\ mem_inv psegsAUS m' /\ stk psegsAUS m' lo (bv_unsigned sp).

Definition ret_postFCSAU (W : list (Z * Z)) (A : Z) (cs : list cell)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F' : bvmap 5 word) (fc' : bv 32) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F' (ret_pc ra) fc' None m' (seg_rom psegsAUS)
    /\ munch W m m' /\ wmono psegsAUS m m' /\ mem_inv psegsAUS m' /\ stk psegsAUS m' lo (bv_unsigned sp)
    /\ rw_cells psegsAUS m' A cs.

Section UnregStmt. Context {rc : runConstT}.

  Definition unreg_stmtSAU (UPRE : mem -> Prop) : Prop :=
    forall RNG (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z),
      UPRE m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.artcells m ->
      stk psegsAUS m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - UNREG_DEPTH -> HIGHMEM_LO <= lo ->
      bv_unsigned sp <= 2 ^ 47 -> mem_inv psegsAUS m -> DeflPremA.relro_noneA m ->
      tp = Z_to_bv 64 RATP_A -> a0 = Z_to_bv 64 EX_GLOBALS -> a1 = Z_to_bv 64 EX_NGLOBALS ->
      rng RNG lo (bv_unsigned sp - lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
      rng RNG IMGSH_LO (IMGSH_HI - IMGSH_LO) ->
      evtF psegsAUS RNG
        (ret_postFSAU ((bv_unsigned sp - UNREG_DEPTH, bv_unsigned sp) :: UW_SAU)
                    ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrAUS.f___asan_unregister_globals) fc None m (seg_rom psegsAUS)).
End UnregStmt.

Definition stdio_exit_postSAU (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (lo : Z) (m : mem) (s : PStateA) : unit -> PStateA -> footprint -> machine_state -> Prop :=
  fun _ s' _ ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (so' : stdout_st) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegsAUS)
    /\ munch [(bv_unsigned sp - 160, bv_unsigned sp); (RSTDOUT, RSTDOUT + 232); (RSTDOUT_BUF, RSTDOUT_BUF + 1024)] m m'
    /\ wmono psegsAUS m m' /\ mem_inv psegsAUS m' /\ stk psegsAUS m' lo (bv_unsigned sp)
    /\ s' = set_so_psa so' s /\ stdout_file m' so' /\ so_buf so' = [] /\ stderr_file m'.

Section StdioStmt. Context {rc : runConstT}.
  Definition stdio_exit_stmtSAU : Prop :=
    forall RNG (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z) (s : PStateA) (guard : word),
      stk psegsAUS m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 160 -> HIGHMEM_LO <= lo -> bv_unsigned sp < 2 ^ 47 ->
      rw_cells psegsAUS m EX_NEEDLOCKS [C1 (Z_to_bv 8 0)] -> rw_cells psegsAUS m EX_OFL [C8 z64] ->
      rw_cells psegsAUS m EX_STDIN_USED [C8 (Z_to_bv 64 RSTDIN_A)] -> rw_cells psegsAUS m RSTDIN_A stdin_cellsSAU ->
      rw_cells psegsAUS m EX_STDOUT_USED [C8 (Z_to_bv 64 RSTDOUT)] ->
      rw_cells psegsAUS m EX_STDERR_USED [C8 (Z_to_bv 64 RSTDERR)] ->
      stdout_file m (psa_so s) -> stderr_file m ->
      DeflPremA.relro_noneA m -> rw_cells psegsAUS m ssp_guard [C8 guard] ->
      mem_inv psegsAUS m -> tp = Z_to_bv 64 RATP_A ->
      rng RNG lo (bv_unsigned sp - lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
      implMDA RNG (stdout_exit_flush psa_so set_so_psa) s
        (stdio_exit_postSAU ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m s)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrAUS.f___stdio_exit) fc None m (seg_rom psegsAUS)).
End StdioStmt.





Lemma relro_keepSAU : forall W (m m' : mem), DeflPremA.relro_noneA m -> munch W m m' ->
  (forall i, ABase.ARELRO_LO <= i < ABase.ARELRO_HI -> outside W i) -> DeflPremA.relro_noneA m'.
Proof.
  intros W m m' HR MU HO. unfold DeflPremA.relro_noneA in *. intros i Hi.
  assert (R : 0 <= i < 2 ^ 64) by (unfold ABase.ARELRO_LO, ABase.ARELRO_HI in Hi; lia).
  rewrite (MU (wa i)); [exact (HR i Hi)|].
  rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa_unsigned by exact R. exact (HO i Hi).
Qed.

Notation EXIT_DEPTH := 1104%Z (only parsing).

Definition exit_prefix_postSAU (sp gp tp s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (lo code : Z) (m : mem)
    : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F' : bvmap 5 word) (fc' : bv 32) (m' : mem),
    ms' = MS (mkR (Z_to_bv 64 EX_RET) (Z_to_bv 64 (bv_unsigned sp + -16)) gp tp t0 t1 t2 (Z_to_bv 64 code) s1
                  a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F' (Z_to_bv 64 AddrAUS.f___stdio_exit) fc' None m' (seg_rom psegsAUS)
    /\ munch ((bv_unsigned sp - EXIT_DEPTH, bv_unsigned sp) :: (EX_LOCK, EX_LOCK + 4) :: (EX_ATX, EX_ATX + 24)
              :: (EX_FIN, EX_FIN + 1) :: (EX_GREG, EX_GREG + 8) :: UW_SAU) m m'
    /\ wmono psegsAUS m m' /\ mem_inv psegsAUS m' /\ stk psegsAUS m' lo (bv_unsigned sp + -16).

Section Prefix. Context {rc : runConstT}.
  Lemma implMDA_prefixSAU : forall {A} RNG (c : Monad.M PStateA A) (s : PStateA)
      (Q : A -> PStateA -> footprint -> machine_state -> Prop) (P : machine_state -> Prop) ms,
    evtF psegsAUS RNG P ms -> (forall ms', P ms' -> implMDA RNG c s Q ms') -> implMDA RNG c s Q ms.
Proof.
  intros A RNG c s Q P ms H K. unfold implMDA in *. eapply ITreeAU2.implF_evtF; [exact H|].
  intros ms' HP. exact (K ms' HP).
Qed.
End Prefix.

Ltac relro_at HR MU :=
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
    let H := fresh "HRc" in
    assert (H : DeflPremA.relro_noneA mc)
      by (eapply relro_keepSAU; [exact HR| exact MU| intros i Hi; unfold ABase.ARELRO_LO, ABase.ARELRO_HI in Hi;
                                cbn [outside]; repeat split; try exact I; lia])
  end.

Definition art_addrSAU (a : Z) : Prop :=
  (addr! (AddrAUS.sec_got_lo + 0x40) <= a < AddrAUS.d____asan_globals_registered)
  \/ (addr! (AddrAUS.d__ZN6__asanL8instanceE + 0xe28) <= a < addr! (AddrAUS.d__ZN11__sanitizer21common_flags_dont_useE + 0x100))

  \/ (addr! (shadow_of AddrAUS.seg2_lo) <= a < addr! (shadow_of AddrAUS.seg2_lo + 1024)).

Lemma artcells_magreeSAU : forall (m m' : mem), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.artcells m ->
  DrvAgree.magree psegsAUS art_addrSAU m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.artcells m'.
Proof.
  intros m m' HA AG. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.artcells in *.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  Local Ltac artT AG := (eapply (DrvAgree.rw_cells_magree _ _ _ _ _ _ AG); [eassumption|]);
    intros a Ha; cbn [cells_size csize Nat.add] in Ha; unfold art_addrSAU; lia.
  split; [artT AG|]. split; [artT AG|]. split; [artT AG|]. split; [artT AG|]. split; [artT AG|].
  split; [artT AG|]. split; [artT AG|]. split; [artT AG|]. split; [artT AG|]. split; [artT AG|].
  split; [artT AG|]. split; [artT AG|]. split; [artT AG|]. split; [artT AG|]. split; [artT AG|].
  split; [artT AG|]. split; [artT AG|]. split; [artT AG|]. split; [artT AG|]. split; [artT AG|].
  split; [artT AG|]. split; [artT AG|]. split; [artT AG|]. split; [artT AG|]. artT AG.
Qed.

Lemma artcells_keepSAU : forall W (m m' : mem), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.artcells m -> munch W m m' -> wmono psegsAUS m m' ->
  (forall x, art_addrSAU x -> outside W x) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.artcells m'.
Proof.
  intros W m m' HA MU WM HO. apply (artcells_magreeSAU m m' HA).
  intros a Ha HP. exact (DrvAgree.magree_of_munch psegsAUS W m m' MU WM a Ha (HO a HP)).
Qed.

Section FiniA.
  Context {rc : runConstT}.
  Variable UPRE : mem -> Prop.
  Variable UADDR : Z -> Prop.

  Hypothesis UADDR_ok : forall a, UADDR a ->
    (AddrAUS.img_lo <= a < AddrAUS.img_hi \/ IMGSH_LO <= a < IMGSH_HI)
    /\ ~ (EX_LOCK <= a < EX_LOCK + 4) /\ ~ (EX_ATX <= a < EX_ATX + 24) /\ ~ (EX_FIN <= a < EX_FIN + 1).
  Hypothesis UPRE_frame : forall m m', UPRE m -> DrvAgree.magree psegsAUS UADDR m m' -> UPRE m'.
  Hypothesis UNREG : unreg_stmtSAU UPRE.

  Lemma upre_keepSAU : forall W (m m' : mem), UPRE m -> munch W m m' -> wmono psegsAUS m m' ->
    (forall x, (AddrAUS.img_lo <= x < AddrAUS.img_hi \/ IMGSH_LO <= x < IMGSH_HI) ->
               ~ (EX_LOCK <= x < EX_LOCK + 4) -> ~ (EX_ATX <= x < EX_ATX + 24) ->
               ~ (EX_FIN <= x < EX_FIN + 1) -> outside W x) ->
    UPRE m'.
Proof.
  intros W m m' HU MU WM HO. apply (UPRE_frame m m' HU).
  intros a Ha HA. destruct (UADDR_ok a HA) as (R & N1 & N2 & N3).
  exact (DrvAgree.magree_of_munch psegsAUS W m m' MU WM a Ha (HO a R N1 N2 N3)).
Qed.
  Lemma upre_stackSAU : forall (m m' : mem) a b, UPRE m -> munch [(a, b)] m m' -> wmono psegsAUS m m' ->
    IMGSH_HI <= a -> UPRE m'.
Proof.
  intros m m' a b HU MU WM Ha. eapply upre_keepSAU; [exact HU| exact MU| exact WM|].
  intros x R _ _ _. cbn [outside]. split; [lia| exact I].
Qed.

  Lemma dtor_firstSAU : forall RNG (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z),
    UPRE m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.artcells m ->
    stk psegsAUS m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 32 - UNREG_DEPTH -> HIGHMEM_LO <= lo ->
    bv_unsigned sp <= 2 ^ 47 ->
    rw_cells psegsAUS m EX_GREG [C8 (Z_to_bv 64 1)] -> DeflPremA.relro_noneA m -> mem_inv psegsAUS m ->
    tp = Z_to_bv 64 RATP_A ->
    rng RNG lo (bv_unsigned sp - lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    rng RNG IMGSH_LO (IMGSH_HI - IMGSH_LO) ->
    evtF psegsAUS RNG
      (ret_postFCSAU ((bv_unsigned sp - 32 - UNREG_DEPTH, bv_unsigned sp) :: (EX_GREG, EX_GREG + 8) :: UW_SAU)
                   EX_GREG [C8 z64] ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAUS.f_zutil__asan__module_dtor) fc None m (seg_rom psegsAUS)).
Proof.
  intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo
    HU HA ST LO HLO SPH GREG HR MI HTP FSTK FIMG FSH.
  destruct (exit_relroSAU m HR) as (_ & _ & _ & GG).
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  unfold HIGHMEM_LO in HLO.
  pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)] m) as MU.
  pose proof (wmono_refl psegsAUS m) as WM.
  xstep. carve_frame 16%nat ST. steps_to (AddrAUS.f___asan_unregister_elf_globals + 0).
  xstep. carve_frame 16%nat ST. steps_to (AddrAUS.f___asan_unregister_globals + 0).
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
    assert (HUc : UPRE mc) by (eapply upre_stackSAU; [exact HU| exact MU| exact WM| lia]);
    assert (HAc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.artcells mc)
      by (eapply artcells_keepSAU; [exact HA| exact MU| exact WM| intros x Hx; unfold art_addrSAU in Hx; cbn [outside]; split; [lia| exact I]]);
    assert (HRc : DeflPremA.relro_noneA mc)
      by (eapply relro_keepSAU; [exact HR| exact MU| intros i Hi; unfold ABase.ARELRO_LO, ABase.ARELRO_HI in Hi; cbn [outside]; split; [lia| exact I]])
  end.
  clear HU HA HR.
  apply (munch_weaken _ ((bv_unsigned sp - 32 - UNREG_DEPTH, bv_unsigned sp) :: (EX_GREG, EX_GREG + 8) :: UW_SAU)) in MU.
  2:{ unfold sub_fp. cbn [outside]. intros x (H1 & _). split; [lia| exact I]. }
  call_sp (UNREG _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _ lo).
  all: try solve [exact HUc | exact HAc | exact HRc | exact HTP | assumption | reflexivity | lia
                 | unfold HIGHMEM_LO; lia | lazymatch goal with |- @eq _ _ _ => vm_compute; reflexivity end].
  1: match goal with |- evtF _ _ _ _ => idtac | |- ?G => fail 100 "UNSOLVED-PREMISE" G end.
  try clear ST. lazymatch goal with H : stk psegsAUS _ lo _ |- _ => rename H into ST end.
  steps_to (AddrAUS.f___asan_unregister_elf_globals + 0x48).
  release_frame FR0 ST (bv_unsigned sp - 16). xstep. xstep. xstep.
  release_frame FR ST (bv_unsigned sp). xstep.
  finish.
Qed.

  Lemma libc_exit_finiSAU : forall RNG (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z) (dso : word),
    UPRE m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.artcells m ->
    stk psegsAUS m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 64 - UNREG_DEPTH -> HIGHMEM_LO <= lo ->
    bv_unsigned sp <= 2 ^ 47 ->
    rw_cells psegsAUS m EX_FIN [C1 (Z_to_bv 8 0)] -> rw_cells psegsAUS m EX_DSO [C8 dso] ->
    rw_cells psegsAUS m EX_GREG [C8 (Z_to_bv 64 1)] -> DeflPremA.relro_noneA m -> mem_inv psegsAUS m ->
    tp = Z_to_bv 64 RATP_A ->
    rng RNG lo (bv_unsigned sp - lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    rng RNG IMGSH_LO (IMGSH_HI - IMGSH_LO) ->
    evtF psegsAUS RNG
      (ret_postFSAU ((bv_unsigned sp - 64 - UNREG_DEPTH, bv_unsigned sp) :: (EX_FIN, EX_FIN + 1) :: (EX_GREG, EX_GREG + 8)
                    :: UW_SAU)
                  ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAUS.f___libc_exit_fini) fc None m (seg_rom psegsAUS)).
Proof.
  intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo dso
    HU HA ST LO HLO SPH FIN DSO GREG HR MI HTP FSTK FIMG FSH.
  destruct (exit_relroSAU m HR) as (GE & GF & _ & _).
  unfold fini_arrSAU, EX_DTORS_SAU in GF. cbn [map app] in GF.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  pose proof HLO as HLO'. unfold HIGHMEM_LO in HLO'.
  pose proof (munch_refl [(bv_unsigned sp - 64 - UNREG_DEPTH, bv_unsigned sp); (EX_FIN, EX_FIN + 1)] m) as MU.
  pose proof (wmono_refl psegsAUS m) as WM.
  Local Ltac relro_now HR MU := eapply relro_keepSAU; [exact HR| exact MU| intros i Hi;
    unfold ABase.ARELRO_LO, ABase.ARELRO_HI in Hi; cbn [outside]; repeat split; try exact I; lia].
  Local Ltac closers HR MU := try solve [assumption | reflexivity | lia | unfold HIGHMEM_LO; lia
    | lazymatch goal with |- @eq _ _ _ => vm_compute; reflexivity end
    | lazymatch goal with |- DeflPremA.relro_noneA _ => relro_now HR MU end].
  Local Ltac at_call := match goal with |- evtF _ _ _ _ => idtac | |- ?G => fail 100 "UNSOLVED-PREMISE" G end.
  Local Ltac st_again ST := try clear ST; lazymatch goal with H : stk psegsAUS _ _ _ |- _ => rename H into ST end.
  xstep. carve_frame 32%nat ST. steps_to (AddrAUS.f___do_fini + 0).

  call_sp (do_finiSAU _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _ lo dso). all: closers HR MU. 1: at_call. st_again ST.

  steps_to (AddrAUS.f_zutil__asan__module_dtor + 0).
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
    assert (HUc : UPRE mc) by (eapply upre_keepSAU; [exact HU| exact MU| exact WM|
      intros xq Rx N1 N2 N3; cbn [outside]; repeat split; try exact I; lia]);
    assert (HAc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.artcells mc)
      by (eapply artcells_keepSAU; [exact HA| exact MU| exact WM| intros xq Hx; unfold art_addrSAU in Hx; cbn [outside];
          repeat split; try exact I; lia])
  end.
  apply (munch_weaken _ ((bv_unsigned sp - 64 - UNREG_DEPTH, bv_unsigned sp) :: (EX_FIN, EX_FIN + 1)
                          :: (EX_GREG, EX_GREG + 8) :: UW_SAU)) in MU.
  2:{ unfold sub_fp. cbn [outside]. intros xq (H1 & H2 & _). repeat split; try exact I; lia. }
  call_sp (dtor_firstSAU _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _ lo). all: try solve [exact HUc | exact HAc]. all: closers HR MU. 1: at_call. st_again ST.
  clear HUc HAc.

  steps_to (AddrAUS.f_uncompr__asan__module_dtor + 0).
  call_sp (dtor_earlySAU AddrAUS.f_uncompr__asan__module_dtor ltac:(cbn [In EX_DTORS_SAU]; tauto) _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _ lo).
  all: closers HR MU. 1: at_call. st_again ST.
  steps_to (AddrAUS.f_trees__asan__module_dtor + 0).
  call_sp (dtor_earlySAU AddrAUS.f_trees__asan__module_dtor ltac:(cbn [In EX_DTORS_SAU]; tauto) _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _ lo).
  all: closers HR MU. 1: at_call. st_again ST.
  steps_to (AddrAUS.f_inffast__asan__module_dtor + 0).
  call_sp (dtor_earlySAU AddrAUS.f_inffast__asan__module_dtor ltac:(cbn [In EX_DTORS_SAU]; tauto) _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _ lo).
  all: closers HR MU. 1: at_call. st_again ST.
  steps_to (AddrAUS.f_inftrees__asan__module_dtor + 0).
  call_sp (dtor_earlySAU AddrAUS.f_inftrees__asan__module_dtor ltac:(cbn [In EX_DTORS_SAU]; tauto) _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _ lo).
  all: closers HR MU. 1: at_call. st_again ST.
  steps_to (AddrAUS.f_infback__asan__module_dtor + 0).
  call_sp (dtor_earlySAU AddrAUS.f_infback__asan__module_dtor ltac:(cbn [In EX_DTORS_SAU]; tauto) _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _ lo).
  all: closers HR MU. 1: at_call. st_again ST.
  steps_to (AddrAUS.f_inflate__asan__module_dtor + 0).
  call_sp (dtor_earlySAU AddrAUS.f_inflate__asan__module_dtor ltac:(cbn [In EX_DTORS_SAU]; tauto) _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _ lo).
  all: closers HR MU. 1: at_call. st_again ST.
  steps_to (AddrAUS.f_gzwrite__asan__module_dtor + 0).
  call_sp (dtor_earlySAU AddrAUS.f_gzwrite__asan__module_dtor ltac:(cbn [In EX_DTORS_SAU]; tauto) _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _ lo).
  all: closers HR MU. 1: at_call. st_again ST.
  steps_to (AddrAUS.f_gzread__asan__module_dtor + 0).
  call_sp (dtor_earlySAU AddrAUS.f_gzread__asan__module_dtor ltac:(cbn [In EX_DTORS_SAU]; tauto) _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _ lo).
  all: closers HR MU. 1: at_call. st_again ST.
  steps_to (AddrAUS.f_gzlib__asan__module_dtor + 0).
  call_sp (dtor_earlySAU AddrAUS.f_gzlib__asan__module_dtor ltac:(cbn [In EX_DTORS_SAU]; tauto) _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _ lo).
  all: closers HR MU. 1: at_call. st_again ST.
  steps_to (AddrAUS.f_deflate__asan__module_dtor + 0).
  call_sp (dtor_earlySAU AddrAUS.f_deflate__asan__module_dtor ltac:(cbn [In EX_DTORS_SAU]; tauto) _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _ lo).
  all: closers HR MU. 1: at_call. st_again ST.
  steps_to (AddrAUS.f_crc32__asan__module_dtor + 0).
  call_sp (dtor_earlySAU AddrAUS.f_crc32__asan__module_dtor ltac:(cbn [In EX_DTORS_SAU]; tauto) _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _ lo).
  all: closers HR MU. 1: at_call. st_again ST.
  steps_to (AddrAUS.f_compress__asan__module_dtor + 0).
  call_sp (dtor_earlySAU AddrAUS.f_compress__asan__module_dtor ltac:(cbn [In EX_DTORS_SAU]; tauto) _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _ lo).
  all: closers HR MU. 1: at_call. st_again ST.
  steps_to (AddrAUS.f_dsl__asan__module_dtor + 0).
  call_sp (dtor_earlySAU AddrAUS.f_dsl__asan__module_dtor ltac:(cbn [In EX_DTORS_SAU]; tauto) _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _ lo).
  all: closers HR MU. 1: at_call. st_again ST.

  steps_to (AddrAUS.f___libc_exit_fini + 0x48).
  release_frame FR ST (bv_unsigned sp). xstep. xstep.
  finish.
Qed.

  Lemma exit_prefixSAU : forall RNG (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo code t : Z) (dso : word),
    UPRE m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.artcells m ->
    stk psegsAUS m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - EXIT_DEPTH -> HIGHMEM_LO <= lo ->
    bv_unsigned sp <= 2 ^ 47 ->
    rw_cells psegsAUS m EX_TID [C4 (Z_to_bv 64 t)] -> 0 < t < 2 ^ 31 ->
    rw_cells psegsAUS m EX_LOCK [C4 z64] -> rw_cells psegsAUS m EX_NEEDLOCKS [C1 (Z_to_bv 8 0)] ->
    atx_cellsSAU m -> rw_cells psegsAUS m EX_COV [C1 (Z_to_bv 8 0)] ->
    rw_cells psegsAUS m EX_FIN [C1 (Z_to_bv 8 0)] -> rw_cells psegsAUS m EX_DSO [C8 dso] ->
    rw_cells psegsAUS m EX_GREG [C8 (Z_to_bv 64 1)] -> DeflPremA.relro_noneA m -> mem_inv psegsAUS m ->
    tp = Z_to_bv 64 RATP_A -> a0 = Z_to_bv 64 code ->
    rng RNG lo (bv_unsigned sp - lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    rng RNG IMGSH_LO (IMGSH_HI - IMGSH_LO) ->
    evtF psegsAUS RNG (exit_prefix_postSAU sp gp tp s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo code m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAUS.f_exit) fc None m (seg_rom psegsAUS)).
Proof.
  intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo code t dso
    HU HA ST LO HLO SPH TID Ht LCK NL ATX COV FIN DSO GREG HR MI HTP HA0 FSTK FIMG FSH.
  subst a0. destruct ATX as (A1 & A2 & A3 & A4 & A5).
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  pose proof HLO as HLO'. unfold HIGHMEM_LO in HLO'.
  pose proof (munch_refl [(bv_unsigned sp - EXIT_DEPTH, bv_unsigned sp); (EX_LOCK, EX_LOCK + 4); (EX_ATX, EX_ATX + 24)] m) as MU.
  pose proof (wmono_refl psegsAUS m) as WM.
  rewrite HTP. unfold RATP_A.
  xstep. carve_frame 16%nat ST.
  steps_to (AddrAUS.f_exit + 0x20).
  amo_step. xstep. amo_step. xstep.
  assert (SX : sx32 (Z_to_bv 64 t) = Z_to_bv 64 t)
    by (unfold sx32; f_equal; rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.unsigned_lit by lia;
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.SysStep.swrap32_small; lia).
  assert (BT : bv_eqb (Z_to_bv 64 0) (Z_to_bv 64 t) = false)
    by (unfold bv_eqb; rewrite !unsigned_lit by lia; apply Z.eqb_neq; lia).
  rewrite SX.
  steps_to (AddrAUS.f_exit + 0x38).
  try (rewrite BT; cbv iota).
  steps_to (AddrAUS.f___funcs_on_exit + 0).
  call_sp (funcs_on_exitSAU _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _ lo). all: try solve [unfold atx_cellsSAU; repeat (split; [assumption|]); assumption]. all: closers HR MU.
  1: at_call. st_again ST.
  steps_to (AddrAUS.f___libc_exit_fini + 0).
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
    assert (HUc : UPRE mc) by (eapply upre_keepSAU; [exact HU| exact MU| exact WM|
      intros xq Rx N1 N2 N3; cbn [outside]; repeat split; try exact I; lia]);
    assert (HAc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.artcells mc)
      by (eapply artcells_keepSAU; [exact HA| exact MU| exact WM| intros xq Hx; unfold art_addrSAU in Hx; cbn [outside];
          repeat split; try exact I; lia])
  end.
  apply (munch_weaken _ ((bv_unsigned sp - EXIT_DEPTH, bv_unsigned sp) :: (EX_LOCK, EX_LOCK + 4) :: (EX_ATX, EX_ATX + 24)
                :: (EX_FIN, EX_FIN + 1) :: (EX_GREG, EX_GREG + 8) :: UW_SAU)) in MU.
  2:{ unfold sub_fp. cbn [outside]. intros xq (H1 & H2 & H3 & _). repeat split; try exact I; lia. }
  call_sp (libc_exit_finiSAU _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _ lo dso). all: try solve [exact HUc | exact HAc]. all: closers HR MU. 1: at_call. st_again ST.
  clear HUc HAc.
  xstep.
  finish.
Qed.



  Hypothesis SEXIT : stdio_exit_stmtSAU.

  Lemma exit_specSAU : forall RNG (s : PStateA) (Q : Empty_set -> PStateA -> footprint -> machine_state -> Prop)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo code : Z),
    exit_kitSAU UPRE m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.artcells m -> stdout_file m (psa_so s) -> DeflPremA.relro_noneA m -> mem_inv psegsAUS m ->
    stk psegsAUS m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - EXIT_DEPTH -> HIGHMEM_LO <= lo ->
    bv_unsigned sp <= 2 ^ 47 ->
    tp = Z_to_bv 64 RATP_A -> a0 = Z_to_bv 64 code ->
    rng RNG lo (bv_unsigned sp - lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    rng RNG IMGSH_LO (IMGSH_HI - IMGSH_LO) ->
    implMDA RNG (Driver.exit_model (Driver.io_S psa_so set_so_psa) code) s Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAUS.f_exit) fc None m (seg_rom psegsAUS)).
Proof.
  intros RNG s Q ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo code
    KIT HA SOF HR MI ST LO HLO SPH HTP HA0 FSTK FIMG FSH.
  destruct KIT as (EC & HU & _).
  destruct EC as (TIDx & LCK & NL & ATX & COV & FIN & DSOx & GREG & OFL & SIU & SIN & SOU & SEU & SEF & GU).
  destruct TIDx as (t & Ht & TID). destruct DSOx as (dso & DSO). destruct GU as (g & GG).
  destruct SOF as (flg & md & tl & bb & SO1 & SO2 & SO3 & SO4 & SO5 & SO6).
  destruct SEF as (flg' & md' & ee & we & tl' & SE).
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  pose proof HLO as HLO'. unfold HIGHMEM_LO in HLO'.
  unfold Driver.exit_model.
  eapply (ImplAKit.implMDA_bind RNG _ _ s
    (fun _ _ _ ms' => exists (sp' gp' tp' x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                             x26 x27 x28 x29 x30 x31 : word) (F' : bvmap 5 word) (fc' : bv 32) (m' : mem),
       ms' = MS (mkR (Z_to_bv 64 EX_RET) sp' gp' tp' x5 x6 x7 (Z_to_bv 64 code) x9 x10 x11 x12 x13 x14 x15 x16 x17
                     x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                F' (Z_to_bv 64 EX_RET) fc' None m' (seg_rom psegsAUS))).
  - change (Driver.io_exit (Driver.io_S psa_so set_so_psa)) with (stdout_exit_flush psa_so set_so_psa).
    eapply implMDA_prefixSAU.
    { eapply (exit_prefixSAU RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                F fc m lo code t dso);
        try first [ exact HU | exact HA | exact ST | exact TID | exact Ht | exact LCK | exact NL | exact ATX | exact COV
              | exact FIN | exact DSO | exact GREG | exact HR | exact MI | exact HTP | exact HA0 | exact FSTK | exact FIMG
              | exact FSH | exact HLO | exact SPH | lia ].
      all: match goal with |- ?G => fail 100 "LEFT-PREMISE" G end. }
    intros ms' P. unfold exit_prefix_postSAU in P.
    destruct P as (y5 & y6 & y7 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & F' & fc' & m'
                   & E & MU & WM & MI' & ST').
    subst ms'.
    Local Ltac trc MU WM := eapply rw_cells_transport; [eassumption | exact MU | exact WM |
      cbn [disjoint_from cells_size csize Nat.add file_cells stdin_cellsSAU]; unfold ssp_guard; repeat split; lia].
    assert (NL' : rw_cells psegsAUS m' EX_NEEDLOCKS [C1 (Z_to_bv 8 0)]) by trc MU WM.
    assert (OFL' : rw_cells psegsAUS m' EX_OFL [C8 z64]) by trc MU WM.
    assert (SIU' : rw_cells psegsAUS m' EX_STDIN_USED [C8 (Z_to_bv 64 RSTDIN_A)]) by trc MU WM.
    assert (SIN' : rw_cells psegsAUS m' RSTDIN_A stdin_cellsSAU) by trc MU WM.
    assert (SOU' : rw_cells psegsAUS m' EX_STDOUT_USED [C8 (Z_to_bv 64 RSTDOUT)]) by trc MU WM.
    assert (SEU' : rw_cells psegsAUS m' EX_STDERR_USED [C8 (Z_to_bv 64 RSTDERR)]) by trc MU WM.
    assert (GG' : rw_cells psegsAUS m' ssp_guard [C8 g]) by trc MU WM.
    assert (SO1' := SO1). assert (SO3' := SO3). assert (SE' := SE).
    eapply rw_cells_transport in SO1'; [| exact MU | exact WM |
      cbn [disjoint_from cells_size csize Nat.add file_cells]; repeat split; lia].
    eapply rw_cells_transport in SO3'; [| exact MU | exact WM | cbn [disjoint_from cells_size csize Nat.add]; repeat split; lia].
    eapply rw_cells_transport in SE'; [| exact MU | exact WM |
      cbn [disjoint_from cells_size csize Nat.add file_cells]; repeat split; lia].
    assert (HR' : DeflPremA.relro_noneA m') by (eapply relro_keepSAU; [exact HR| exact MU| intros i Hi;
      unfold ABase.ARELRO_LO, ABase.ARELRO_HI in Hi; cbn [outside]; repeat split; try exact I; lia]).
    eapply ImplAKit.implMDA_mono.
    + eapply (SEXIT RNG (Z_to_bv 64 EX_RET) (Z_to_bv 64 (bv_unsigned sp + -16)) gp tp y5 y6 y7 (Z_to_bv 64 code) s1
                y10 y11 y12 y13 y14 y15 y16 y17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 y28 y29 y30 y31 F' fc' m' lo s g).
      all: try rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.unsigned_lit by lia.
      all: try first [ exact ST' | exact NL' | exact OFL' | exact SIU' | exact SIN' | exact SOU' | exact SEU' | exact GG'
                 | exact HR' | exact MI' | exact HTP | exact HLO | exact FIMG | lia
                 | exists flg, md, tl, bb; repeat (split; [assumption|]); assumption
                 | exists flg', md', ee, we, tl'; exact SE'
                 | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact FSTK| |]; lia ].
      all: match goal with |- ?G => fail 100 "LEFT-SEXIT-PREMISE" G end.
    + intros [] s' RNG' ms' PO. unfold stdio_exit_postSAU in PO.
      destruct PO as (z5 & z6 & z7 & z10 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z28 & z29 & z30 & z31 & so' & m''
                      & E & _).
      subst ms'.
      replace (ret_pc (Z_to_bv 64 EX_RET)) with (Z_to_bv 64 EX_RET) by (symmetry; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.ret_pc_even; [lia| reflexivity]).
      repeat eexists.
  - intros [] s' RNG' ms' PQ.
    destruct PQ as (sp' & gp' & tp' & x5 & x6 & x7 & x9 & x10 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & x18 & x19 & x20
                    & x21 & x22 & x23 & x24 & x25 & x26 & x27 & x28 & x29 & x30 & x31 & F' & fc' & m' & E).
    subst ms'.
    unfold implMDA, msys, enode. cbn [ITreeAU2.implF].
    xstep. xstep. xstep. xstep.
    step_ecall.
    split.
    + cbn. split; [split; [right; reflexivity| reflexivity]| exact I].
    + intros rsp RNG'' _. cbv beta. destruct (dec_exit rsp) as [[]|].
      apply ITreeAU2.implF_ret_unr.
Qed.
End FiniA.
