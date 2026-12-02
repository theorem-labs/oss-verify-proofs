(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Driver.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StdioFilesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplAKit DeflPremA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import SysStepF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ExitKitSA.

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





Lemma image_bytes_nthSA : forall segs n A bs, image_bytes segs A n = Some bs ->
  forall i, (i < n)%nat -> seg_rom segs (wa (A + Z.of_nat i)) = nth_error bs i.
Proof.
  intros segs. induction n as [|n IH]; intros A bs H i Hi; [lia|].
  cbn in H. destruct (seg_rom segs (wa A)) as [b|] eqn:E; [|discriminate].
  destruct (image_bytes segs (A + 1) n) as [bs'|] eqn:E2; [|discriminate].
  injection H as <-. destruct i as [|i].
  - cbn. rewrite Z.add_0_r. exact E.
  - cbn [nth_error]. replace (A + Z.of_nat (S i)) with (A + 1 + Z.of_nat i) by lia. apply IH; [exact E2| lia].
Qed.

Lemma ro_cells_relroSA : forall (m : mem) A cs, DeflPremA.relro_noneA m ->
  ABase.ARELRO_LO <= A -> A + Z.of_nat (cells_size cs) <= ABase.ARELRO_HI -> cells_wf cs ->
  option_map (map bv_unsigned) (image_bytes psegsAS A (cells_size cs)) = Some (map bv_unsigned (cells_bytes cs)) ->
  ro_cells psegsAS m A cs.
Proof.
  intros m A cs HR HLO HHI WF HIMG.
  destruct (image_bytes psegsAS A (cells_size cs)) as [ibs|] eqn:EI; [|discriminate].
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
  exact (image_bytes_nthSA psegsAS _ _ _ EI i Hi).
Qed.

Definition fini_arrSA : list cell :=
  map (fun a => C8 (Z_to_bv 64 a)) (EX_DTORS_SA ++ [AddrAS.f___do_fini]).

Section Relro. Context {rc : runConstT}.
  Lemma exit_relroSA : forall m, DeflPremA.relro_noneA m ->
    ro_cells psegsAS m AddrAS.a___libc_exit_fini_1 [C8 (Z_to_bv 64 AddrAS.d__ZL7preinit); C8 (Z_to_bv 64 AddrAS.sec_fini_array_lo)]
    /\ ro_cells psegsAS m AddrAS.sec_fini_array_lo fini_arrSA
    /\ ro_cells psegsAS m AddrAS.a___do_fini_1 [C8 (Z_to_bv 64 AddrAS.f___cxa_finalize); C8 z64]
    /\ ro_cells psegsAS m AddrAS.a_dsl__asan__module_dtor_1 [C8 (Z_to_bv 64 EX_GLOBALS); C8 (Z_to_bv 64 (EX_GLOBALS + 64 * EX_NGLOBALS))].
Proof.
  intros m HR.
  assert (K : forall A cs, ABase.ARELRO_LO <= A -> A + Z.of_nat (cells_size cs) <= ABase.ARELRO_HI -> cells_wf cs ->
      option_map (map bv_unsigned) (image_bytes psegsAS A (cells_size cs)) = Some (map bv_unsigned (cells_bytes cs)) ->
      ro_cells psegsAS m A cs) by (intros A cs H1 H2 H3 H4; exact (ro_cells_relroSA m A cs HR H1 H2 H3 H4)).
  split; [|split; [|split]]; apply K;
    first [vm_compute; reflexivity | vm_compute; exact I | vm_compute; congruence | cbn; repeat constructor].
Qed.
End Relro.


Definition foe_postSA (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegsAS)
    /\ munch [(bv_unsigned sp - 48, bv_unsigned sp); (EX_ATX, EX_ATX + 24)] m m' /\ wmono psegsAS m m' /\ mem_inv psegsAS m'
    /\ stk psegsAS m' lo (bv_unsigned sp).

Section Foe. Context {rc : runConstT}.
  Lemma funcs_on_exitSA : forall RNG (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z),
    stk psegsAS m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 48 -> AddrAS.img_hi <= lo ->
    atx_cellsSA m -> rw_cells psegsAS m EX_NEEDLOCKS [C1 (Z_to_bv 8 0)] -> rw_cells psegsAS m EX_COV [C1 (Z_to_bv 8 0)] ->
    mem_inv psegsAS m ->
    rng RNG lo (bv_unsigned sp - lo) -> rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    evtF psegsAS RNG (foe_postSA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAS.f___funcs_on_exit) fc None m (seg_rom psegsAS)).
Proof.
  intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo
    ST LO LOLO ATX NL COV MI FSTK FIMG.
  destruct ATX as (A1 & A2 & A3 & A4 & A5).
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  pose proof (munch_refl [(bv_unsigned sp - 48, bv_unsigned sp); (EX_ATX, EX_ATX + 24)] m) as MU.
  pose proof (wmono_refl psegsAS m) as WM.
  xstep. carve_frame 48%nat ST.
  steps_to (AddrAS.f___funcs_on_exit + 0x2c).
  steps_to (AddrAS.f___funcs_on_exit + 0x74).
  steps_to (AddrAS.f___funcs_on_exit + 0x80).
  steps_to (AddrAS.f___funcs_on_exit + 0x88).
  steps_to (AddrAS.f___funcs_on_exit + 0xc4).
  release_frame FR ST (bv_unsigned sp).
  xstep. xstep. xstep. xstep.
  finish.
Qed.
End Foe.

Definition ret_postSA (W : list (Z * Z)) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word)
    (fc : bv 32) (lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegsAS)
    /\ munch W m m' /\ wmono psegsAS m m' /\ mem_inv psegsAS m' /\ stk psegsAS m' lo (bv_unsigned sp).

Section DoFini. Context {rc : runConstT}.
  Lemma do_finiSA : forall RNG (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z) (dso : word),
    stk psegsAS m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 16 -> AddrAS.img_hi <= lo ->
    rw_cells psegsAS m EX_FIN [C1 (Z_to_bv 8 0)] -> rw_cells psegsAS m EX_DSO [C8 dso] ->
    DeflPremA.relro_noneA m -> mem_inv psegsAS m ->
    rng RNG lo (bv_unsigned sp - lo) -> rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    evtF psegsAS RNG
      (ret_postSA [(bv_unsigned sp - 16, bv_unsigned sp); (EX_FIN, EX_FIN + 1)]
                 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAS.f___do_fini) fc None m (seg_rom psegsAS)).
Proof.
  intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo dso
    ST LO LOLO FIN DSO HR MI FSTK FIMG.
  destruct (exit_relroSA m HR) as (_ & _ & GD & _).
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp); (EX_FIN, EX_FIN + 1)] m) as MU.
  pose proof (wmono_refl psegsAS m) as WM.
  xstep. carve_frame 16%nat ST. steps_to (AddrAS.f___do_fini + 0x8c).
  release_frame FR ST (bv_unsigned sp). xstep.
  finish.
Qed.
End DoFini.

Section DtorEarly. Context {rc : runConstT}.

  Definition dtor_early_stmtSA (D : Z) : Prop :=
      forall RNG (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
        (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z),
      stk psegsAS m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 32 -> AddrAS.img_hi <= lo ->
      rw_cells psegsAS m EX_GREG [C8 z64] -> DeflPremA.relro_noneA m -> mem_inv psegsAS m ->
      rng RNG lo (bv_unsigned sp - lo) -> rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
      evtF psegsAS RNG
        (ret_postSA [(bv_unsigned sp - 32, bv_unsigned sp)] ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 D) fc None m (seg_rom psegsAS)).
  Lemma dtor_early_dslSA : dtor_early_stmtSA AddrAS.f_dsl__asan__module_dtor.
  Proof.
    intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo
      ST LO LOLO GREG HR MI FSTK FIMG.
    destruct (exit_relroSA m HR) as (_ & _ & _ & GG).
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    xstep. carve_frame 16%nat ST. steps_to (AddrAS.f___asan_unregister_elf_globals + 0).
    xstep. carve_frame 16%nat ST. steps_to (AddrAS.f___asan_unregister_elf_globals + 0x48).
    release_frame FR0 ST (bv_unsigned sp - 16). xstep. xstep. xstep.
    release_frame FR ST (bv_unsigned sp). xstep.
    finish.
  Qed.
  Lemma dtor_early_compressSA : dtor_early_stmtSA AddrAS.f_compress__asan__module_dtor.
  Proof.
    intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo
      ST LO LOLO GREG HR MI FSTK FIMG.
    destruct (exit_relroSA m HR) as (_ & _ & _ & GG).
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    xstep. carve_frame 16%nat ST. steps_to (AddrAS.f___asan_unregister_elf_globals + 0).
    xstep. carve_frame 16%nat ST. steps_to (AddrAS.f___asan_unregister_elf_globals + 0x48).
    release_frame FR0 ST (bv_unsigned sp - 16). xstep. xstep. xstep.
    release_frame FR ST (bv_unsigned sp). xstep.
    finish.
  Qed.
  Lemma dtor_early_crc32SA : dtor_early_stmtSA AddrAS.f_crc32__asan__module_dtor.
  Proof.
    intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo
      ST LO LOLO GREG HR MI FSTK FIMG.
    destruct (exit_relroSA m HR) as (_ & _ & _ & GG).
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    xstep. carve_frame 16%nat ST. steps_to (AddrAS.f___asan_unregister_elf_globals + 0).
    xstep. carve_frame 16%nat ST. steps_to (AddrAS.f___asan_unregister_elf_globals + 0x48).
    release_frame FR0 ST (bv_unsigned sp - 16). xstep. xstep. xstep.
    release_frame FR ST (bv_unsigned sp). xstep.
    finish.
  Qed.
  Lemma dtor_early_deflateSA : dtor_early_stmtSA AddrAS.f_deflate__asan__module_dtor.
  Proof.
    intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo
      ST LO LOLO GREG HR MI FSTK FIMG.
    destruct (exit_relroSA m HR) as (_ & _ & _ & GG).
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    xstep. carve_frame 16%nat ST. steps_to (AddrAS.f___asan_unregister_elf_globals + 0).
    xstep. carve_frame 16%nat ST. steps_to (AddrAS.f___asan_unregister_elf_globals + 0x48).
    release_frame FR0 ST (bv_unsigned sp - 16). xstep. xstep. xstep.
    release_frame FR ST (bv_unsigned sp). xstep.
    finish.
  Qed.
  Lemma dtor_early_gzlibSA : dtor_early_stmtSA AddrAS.f_gzlib__asan__module_dtor.
  Proof.
    intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo
      ST LO LOLO GREG HR MI FSTK FIMG.
    destruct (exit_relroSA m HR) as (_ & _ & _ & GG).
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    xstep. carve_frame 16%nat ST. steps_to (AddrAS.f___asan_unregister_elf_globals + 0).
    xstep. carve_frame 16%nat ST. steps_to (AddrAS.f___asan_unregister_elf_globals + 0x48).
    release_frame FR0 ST (bv_unsigned sp - 16). xstep. xstep. xstep.
    release_frame FR ST (bv_unsigned sp). xstep.
    finish.
  Qed.
  Lemma dtor_early_gzreadSA : dtor_early_stmtSA AddrAS.f_gzread__asan__module_dtor.
  Proof.
    intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo
      ST LO LOLO GREG HR MI FSTK FIMG.
    destruct (exit_relroSA m HR) as (_ & _ & _ & GG).
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    xstep. carve_frame 16%nat ST. steps_to (AddrAS.f___asan_unregister_elf_globals + 0).
    xstep. carve_frame 16%nat ST. steps_to (AddrAS.f___asan_unregister_elf_globals + 0x48).
    release_frame FR0 ST (bv_unsigned sp - 16). xstep. xstep. xstep.
    release_frame FR ST (bv_unsigned sp). xstep.
    finish.
  Qed.
  Lemma dtor_early_gzwriteSA : dtor_early_stmtSA AddrAS.f_gzwrite__asan__module_dtor.
  Proof.
    intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo
      ST LO LOLO GREG HR MI FSTK FIMG.
    destruct (exit_relroSA m HR) as (_ & _ & _ & GG).
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    xstep. carve_frame 16%nat ST. steps_to (AddrAS.f___asan_unregister_elf_globals + 0).
    xstep. carve_frame 16%nat ST. steps_to (AddrAS.f___asan_unregister_elf_globals + 0x48).
    release_frame FR0 ST (bv_unsigned sp - 16). xstep. xstep. xstep.
    release_frame FR ST (bv_unsigned sp). xstep.
    finish.
  Qed.
  Lemma dtor_early_inflateSA : dtor_early_stmtSA AddrAS.f_inflate__asan__module_dtor.
  Proof.
    intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo
      ST LO LOLO GREG HR MI FSTK FIMG.
    destruct (exit_relroSA m HR) as (_ & _ & _ & GG).
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    xstep. carve_frame 16%nat ST. steps_to (AddrAS.f___asan_unregister_elf_globals + 0).
    xstep. carve_frame 16%nat ST. steps_to (AddrAS.f___asan_unregister_elf_globals + 0x48).
    release_frame FR0 ST (bv_unsigned sp - 16). xstep. xstep. xstep.
    release_frame FR ST (bv_unsigned sp). xstep.
    finish.
  Qed.
  Lemma dtor_early_infbackSA : dtor_early_stmtSA AddrAS.f_infback__asan__module_dtor.
  Proof.
    intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo
      ST LO LOLO GREG HR MI FSTK FIMG.
    destruct (exit_relroSA m HR) as (_ & _ & _ & GG).
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    xstep. carve_frame 16%nat ST. steps_to (AddrAS.f___asan_unregister_elf_globals + 0).
    xstep. carve_frame 16%nat ST. steps_to (AddrAS.f___asan_unregister_elf_globals + 0x48).
    release_frame FR0 ST (bv_unsigned sp - 16). xstep. xstep. xstep.
    release_frame FR ST (bv_unsigned sp). xstep.
    finish.
  Qed.
  Lemma dtor_early_inftreesSA : dtor_early_stmtSA AddrAS.f_inftrees__asan__module_dtor.
  Proof.
    intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo
      ST LO LOLO GREG HR MI FSTK FIMG.
    destruct (exit_relroSA m HR) as (_ & _ & _ & GG).
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    xstep. carve_frame 16%nat ST. steps_to (AddrAS.f___asan_unregister_elf_globals + 0).
    xstep. carve_frame 16%nat ST. steps_to (AddrAS.f___asan_unregister_elf_globals + 0x48).
    release_frame FR0 ST (bv_unsigned sp - 16). xstep. xstep. xstep.
    release_frame FR ST (bv_unsigned sp). xstep.
    finish.
  Qed.
  Lemma dtor_early_inffastSA : dtor_early_stmtSA AddrAS.f_inffast__asan__module_dtor.
  Proof.
    intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo
      ST LO LOLO GREG HR MI FSTK FIMG.
    destruct (exit_relroSA m HR) as (_ & _ & _ & GG).
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    xstep. carve_frame 16%nat ST. steps_to (AddrAS.f___asan_unregister_elf_globals + 0).
    xstep. carve_frame 16%nat ST. steps_to (AddrAS.f___asan_unregister_elf_globals + 0x48).
    release_frame FR0 ST (bv_unsigned sp - 16). xstep. xstep. xstep.
    release_frame FR ST (bv_unsigned sp). xstep.
    finish.
  Qed.
  Lemma dtor_early_treesSA : dtor_early_stmtSA AddrAS.f_trees__asan__module_dtor.
  Proof.
    intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo
      ST LO LOLO GREG HR MI FSTK FIMG.
    destruct (exit_relroSA m HR) as (_ & _ & _ & GG).
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    xstep. carve_frame 16%nat ST. steps_to (AddrAS.f___asan_unregister_elf_globals + 0).
    xstep. carve_frame 16%nat ST. steps_to (AddrAS.f___asan_unregister_elf_globals + 0x48).
    release_frame FR0 ST (bv_unsigned sp - 16). xstep. xstep. xstep.
    release_frame FR ST (bv_unsigned sp). xstep.
    finish.
  Qed.
  Lemma dtor_early_uncomprSA : dtor_early_stmtSA AddrAS.f_uncompr__asan__module_dtor.
  Proof.
    intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo
      ST LO LOLO GREG HR MI FSTK FIMG.
    destruct (exit_relroSA m HR) as (_ & _ & _ & GG).
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    xstep. carve_frame 16%nat ST. steps_to (AddrAS.f___asan_unregister_elf_globals + 0).
    xstep. carve_frame 16%nat ST. steps_to (AddrAS.f___asan_unregister_elf_globals + 0x48).
    release_frame FR0 ST (bv_unsigned sp - 16). xstep. xstep. xstep.
    release_frame FR ST (bv_unsigned sp). xstep.
    finish.
  Qed.
  Lemma dtor_early_zutilSA : dtor_early_stmtSA AddrAS.f_zutil__asan__module_dtor.
  Proof.
    intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo
      ST LO LOLO GREG HR MI FSTK FIMG.
    destruct (exit_relroSA m HR) as (_ & _ & _ & GG).
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    xstep. carve_frame 16%nat ST. steps_to (AddrAS.f___asan_unregister_elf_globals + 0).
    xstep. carve_frame 16%nat ST. steps_to (AddrAS.f___asan_unregister_elf_globals + 0x48).
    release_frame FR0 ST (bv_unsigned sp - 16). xstep. xstep. xstep.
    release_frame FR ST (bv_unsigned sp). xstep.
    finish.
  Qed.

  Lemma dtor_earlySA : forall D, In D EX_DTORS_SA ->
    forall RNG (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z),
    stk psegsAS m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 32 -> AddrAS.img_hi <= lo ->
    rw_cells psegsAS m EX_GREG [C8 z64] -> DeflPremA.relro_noneA m -> mem_inv psegsAS m ->
    rng RNG lo (bv_unsigned sp - lo) -> rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    evtF psegsAS RNG
      (ret_postSA [(bv_unsigned sp - 32, bv_unsigned sp)] ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 D) fc None m (seg_rom psegsAS)).
Proof.
  intros D HD. unfold EX_DTORS_SA in HD. cbn [In] in HD.
  destruct HD as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]]]]]]].
  - exact dtor_early_dslSA.
  - exact dtor_early_compressSA.
  - exact dtor_early_crc32SA.
  - exact dtor_early_deflateSA.
  - exact dtor_early_gzlibSA.
  - exact dtor_early_gzreadSA.
  - exact dtor_early_gzwriteSA.
  - exact dtor_early_inflateSA.
  - exact dtor_early_infbackSA.
  - exact dtor_early_inftreesSA.
  - exact dtor_early_inffastSA.
  - exact dtor_early_treesSA.
  - exact dtor_early_uncomprSA.
  - exact dtor_early_zutilSA.
Qed.
End DtorEarly.

Notation UNREG_DEPTH := 1024%Z (only parsing).

Notation IMGSH_LO := (addr! (shadow_of AddrAS.img_lo)) (only parsing).
Notation IMGSH_HI := (addr! (shadow_of AddrAS.img_hi)) (only parsing).
Notation UW_SA := [(IMGSH_LO, IMGSH_HI); (AddrAS.d___odr_asan_gen_fa_n, AddrAS.d_tramp_ext); (AddrAS.d__ZN6__asanL14mu_for_globalsE, AddrAS.d__ZZN6__asanL14DynInitGlobalsEvE11placeholder)]%Z (only parsing).

Lemma UW_A_shadow : shadow_of AddrAS.img_lo = IMGSH_LO /\ shadow_of AddrAS.img_hi = IMGSH_HI.
Proof.
  split; vm_compute; reflexivity.
Qed.

Definition ret_postFSA (W : list (Z * Z)) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (lo : Z) (m : mem)
    : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F' : bvmap 5 word) (fc' : bv 32) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F' (ret_pc ra) fc' None m' (seg_rom psegsAS)
    /\ munch W m m' /\ wmono psegsAS m m' /\ mem_inv psegsAS m' /\ stk psegsAS m' lo (bv_unsigned sp).

Definition ret_postFCSA (W : list (Z * Z)) (A : Z) (cs : list cell)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F' : bvmap 5 word) (fc' : bv 32) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F' (ret_pc ra) fc' None m' (seg_rom psegsAS)
    /\ munch W m m' /\ wmono psegsAS m m' /\ mem_inv psegsAS m' /\ stk psegsAS m' lo (bv_unsigned sp)
    /\ rw_cells psegsAS m' A cs.

Section UnregStmt. Context {rc : runConstT}.

  Definition unreg_stmtSA (UPRE : mem -> Prop) : Prop :=
    forall RNG (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z),
      UPRE m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.artcells m ->
      stk psegsAS m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - UNREG_DEPTH -> HIGHMEM_LO <= lo ->
      bv_unsigned sp <= 2 ^ 47 -> mem_inv psegsAS m -> DeflPremA.relro_noneA m ->
      tp = Z_to_bv 64 RATP_A -> a0 = Z_to_bv 64 EX_GLOBALS -> a1 = Z_to_bv 64 EX_NGLOBALS ->
      rng RNG lo (bv_unsigned sp - lo) -> rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
      rng RNG IMGSH_LO (IMGSH_HI - IMGSH_LO) ->
      evtF psegsAS RNG
        (ret_postFSA ((bv_unsigned sp - UNREG_DEPTH, bv_unsigned sp) :: UW_SA)
                    ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrAS.f___asan_unregister_globals) fc None m (seg_rom psegsAS)).
End UnregStmt.

Definition stdio_exit_postSA (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (lo : Z) (m : mem) (s : PStateA) : unit -> PStateA -> footprint -> machine_state -> Prop :=
  fun _ s' _ ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (so' : stdout_st) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegsAS)
    /\ munch [(bv_unsigned sp - 160, bv_unsigned sp); (RSTDOUT, RSTDOUT + 232); (RSTDOUT_BUF, RSTDOUT_BUF + 1024)] m m'
    /\ wmono psegsAS m m' /\ mem_inv psegsAS m' /\ stk psegsAS m' lo (bv_unsigned sp)
    /\ s' = set_so_psa so' s /\ stdout_file m' so' /\ so_buf so' = [] /\ stderr_file m'.

Section StdioStmt. Context {rc : runConstT}.
  Definition stdio_exit_stmtSA : Prop :=
    forall RNG (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z) (s : PStateA) (guard : word),
      stk psegsAS m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 160 -> HIGHMEM_LO <= lo -> bv_unsigned sp < 2 ^ 47 ->
      rw_cells psegsAS m EX_NEEDLOCKS [C1 (Z_to_bv 8 0)] -> rw_cells psegsAS m EX_OFL [C8 z64] ->
      rw_cells psegsAS m EX_STDIN_USED [C8 (Z_to_bv 64 RSTDIN_A)] -> rw_cells psegsAS m RSTDIN_A stdin_cellsSA ->
      rw_cells psegsAS m EX_STDOUT_USED [C8 (Z_to_bv 64 RSTDOUT)] ->
      rw_cells psegsAS m EX_STDERR_USED [C8 (Z_to_bv 64 RSTDERR)] ->
      stdout_file m (psa_so s) -> stderr_file m ->
      DeflPremA.relro_noneA m -> rw_cells psegsAS m ssp_guard [C8 guard] ->
      mem_inv psegsAS m -> tp = Z_to_bv 64 RATP_A ->
      rng RNG lo (bv_unsigned sp - lo) -> rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
      implMDA RNG (stdout_exit_flush psa_so set_so_psa) s
        (stdio_exit_postSA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m s)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrAS.f___stdio_exit) fc None m (seg_rom psegsAS)).
End StdioStmt.





Lemma relro_keepSA : forall W (m m' : mem), DeflPremA.relro_noneA m -> munch W m m' ->
  (forall i, ABase.ARELRO_LO <= i < ABase.ARELRO_HI -> outside W i) -> DeflPremA.relro_noneA m'.
Proof.
  intros W m m' HR MU HO. unfold DeflPremA.relro_noneA in *. intros i Hi.
  assert (R : 0 <= i < 2 ^ 64) by (unfold ABase.ARELRO_LO, ABase.ARELRO_HI in Hi; lia).
  rewrite (MU (wa i)); [exact (HR i Hi)|].
  rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa_unsigned by exact R. exact (HO i Hi).
Qed.

Notation EXIT_DEPTH := 1104%Z (only parsing).

Definition exit_prefix_postSA (sp gp tp s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (lo code : Z) (m : mem)
    : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F' : bvmap 5 word) (fc' : bv 32) (m' : mem),
    ms' = MS (mkR (Z_to_bv 64 EX_RET) (Z_to_bv 64 (bv_unsigned sp + -16)) gp tp t0 t1 t2 (Z_to_bv 64 code) s1
                  a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F' (Z_to_bv 64 AddrAS.f___stdio_exit) fc' None m' (seg_rom psegsAS)
    /\ munch ((bv_unsigned sp - EXIT_DEPTH, bv_unsigned sp) :: (EX_LOCK, EX_LOCK + 4) :: (EX_ATX, EX_ATX + 24)
              :: (EX_FIN, EX_FIN + 1) :: (EX_GREG, EX_GREG + 8) :: UW_SA) m m'
    /\ wmono psegsAS m m' /\ mem_inv psegsAS m' /\ stk psegsAS m' lo (bv_unsigned sp + -16).

Section Prefix. Context {rc : runConstT}.
  Lemma implMDA_prefixSA : forall {A} RNG (c : Monad.M PStateA A) (s : PStateA)
      (Q : A -> PStateA -> footprint -> machine_state -> Prop) (P : machine_state -> Prop) ms,
    evtF psegsAS RNG P ms -> (forall ms', P ms' -> implMDA RNG c s Q ms') -> implMDA RNG c s Q ms.
Proof.
  intros A RNG c s Q P ms H K. unfold implMDA in *. eapply ITreeAU2.implF_evtF; [exact H|].
  intros ms' HP. exact (K ms' HP).
Qed.
End Prefix.

Ltac relro_at HR MU :=
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
    let H := fresh "HRc" in
    assert (H : DeflPremA.relro_noneA mc)
      by (eapply relro_keepSA; [exact HR| exact MU| intros i Hi; unfold ABase.ARELRO_LO, ABase.ARELRO_HI in Hi;
                                cbn [outside]; repeat split; try exact I; lia])
  end.

Definition art_addrSA (a : Z) : Prop :=
  (addr! (AddrAS.sec_got_lo + 0x40) <= a < AddrAS.d____asan_globals_registered)
  \/ (addr! (AddrAS.d__ZN6__asanL8instanceE + 0xe28) <= a < addr! (AddrAS.d__ZN11__sanitizer21common_flags_dont_useE + 0x100))
  \/ (addr! (shadow_of (AddrAS.d_configuration_table - 92 * 8)) <= a < addr! (shadow_of (AddrAS.d_configuration_table - 92 * 8) + 1024)).

Lemma artcells_magreeSA : forall (m m' : mem), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.artcells m ->
  DrvAgree.magree psegsAS art_addrSA m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.artcells m'.
Proof.
  intros m m' HA AG. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.artcells in *.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  Local Ltac artT AG := (eapply (DrvAgree.rw_cells_magree _ _ _ _ _ _ AG); [eassumption|]);
    intros a Ha; cbn [cells_size csize Nat.add] in Ha; unfold art_addrSA; lia.
  split; [artT AG|]. split; [artT AG|]. split; [artT AG|]. split; [artT AG|]. split; [artT AG|].
  split; [artT AG|]. split; [artT AG|]. split; [artT AG|]. split; [artT AG|]. split; [artT AG|].
  split; [artT AG|]. split; [artT AG|]. split; [artT AG|]. split; [artT AG|]. split; [artT AG|].
  split; [artT AG|]. split; [artT AG|]. split; [artT AG|]. split; [artT AG|]. split; [artT AG|].
  split; [artT AG|]. split; [artT AG|]. split; [artT AG|]. split; [artT AG|]. artT AG.
Qed.

Lemma artcells_keepSA : forall W (m m' : mem), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.artcells m -> munch W m m' -> wmono psegsAS m m' ->
  (forall x, art_addrSA x -> outside W x) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.artcells m'.
Proof.
  intros W m m' HA MU WM HO. apply (artcells_magreeSA m m' HA).
  intros a Ha HP. exact (DrvAgree.magree_of_munch psegsAS W m m' MU WM a Ha (HO a HP)).
Qed.

Section FiniA.
  Context {rc : runConstT}.
  Variable UPRE : mem -> Prop.
  Variable UADDR : Z -> Prop.

  Hypothesis UADDR_ok : forall a, UADDR a ->
    (AddrAS.img_lo <= a < AddrAS.img_hi \/ IMGSH_LO <= a < IMGSH_HI)
    /\ ~ (EX_LOCK <= a < EX_LOCK + 4) /\ ~ (EX_ATX <= a < EX_ATX + 24) /\ ~ (EX_FIN <= a < EX_FIN + 1).
  Hypothesis UPRE_frame : forall m m', UPRE m -> DrvAgree.magree psegsAS UADDR m m' -> UPRE m'.
  Hypothesis UNREG : unreg_stmtSA UPRE.

  Lemma upre_keepSA : forall W (m m' : mem), UPRE m -> munch W m m' -> wmono psegsAS m m' ->
    (forall x, (AddrAS.img_lo <= x < AddrAS.img_hi \/ IMGSH_LO <= x < IMGSH_HI) ->
               ~ (EX_LOCK <= x < EX_LOCK + 4) -> ~ (EX_ATX <= x < EX_ATX + 24) ->
               ~ (EX_FIN <= x < EX_FIN + 1) -> outside W x) ->
    UPRE m'.
Proof.
  intros W m m' HU MU WM HO. apply (UPRE_frame m m' HU).
  intros a Ha HA. destruct (UADDR_ok a HA) as (R & N1 & N2 & N3).
  exact (DrvAgree.magree_of_munch psegsAS W m m' MU WM a Ha (HO a R N1 N2 N3)).
Qed.
  Lemma upre_stackSA : forall (m m' : mem) a b, UPRE m -> munch [(a, b)] m m' -> wmono psegsAS m m' ->
    IMGSH_HI <= a -> UPRE m'.
Proof.
  intros m m' a b HU MU WM Ha. eapply upre_keepSA; [exact HU| exact MU| exact WM|].
  intros x R _ _ _. cbn [outside]. split; [lia| exact I].
Qed.

  Lemma dtor_firstSA : forall RNG (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z),
    UPRE m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.artcells m ->
    stk psegsAS m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 32 - UNREG_DEPTH -> HIGHMEM_LO <= lo ->
    bv_unsigned sp <= 2 ^ 47 ->
    rw_cells psegsAS m EX_GREG [C8 (Z_to_bv 64 1)] -> DeflPremA.relro_noneA m -> mem_inv psegsAS m ->
    tp = Z_to_bv 64 RATP_A ->
    rng RNG lo (bv_unsigned sp - lo) -> rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    rng RNG IMGSH_LO (IMGSH_HI - IMGSH_LO) ->
    evtF psegsAS RNG
      (ret_postFCSA ((bv_unsigned sp - 32 - UNREG_DEPTH, bv_unsigned sp) :: (EX_GREG, EX_GREG + 8) :: UW_SA)
                   EX_GREG [C8 z64] ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAS.f_zutil__asan__module_dtor) fc None m (seg_rom psegsAS)).
Proof.
  intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo
    HU HA ST LO HLO SPH GREG HR MI HTP FSTK FIMG FSH.
  destruct (exit_relroSA m HR) as (_ & _ & _ & GG).
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  unfold HIGHMEM_LO in HLO.
  pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)] m) as MU.
  pose proof (wmono_refl psegsAS m) as WM.
  xstep. carve_frame 16%nat ST. steps_to (AddrAS.f___asan_unregister_elf_globals + 0).
  xstep. carve_frame 16%nat ST. steps_to (AddrAS.f___asan_unregister_globals + 0).
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
    assert (HUc : UPRE mc) by (eapply upre_stackSA; [exact HU| exact MU| exact WM| lia]);
    assert (HAc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.artcells mc)
      by (eapply artcells_keepSA; [exact HA| exact MU| exact WM| intros x Hx; unfold art_addrSA in Hx; cbn [outside]; split; [lia| exact I]]);
    assert (HRc : DeflPremA.relro_noneA mc)
      by (eapply relro_keepSA; [exact HR| exact MU| intros i Hi; unfold ABase.ARELRO_LO, ABase.ARELRO_HI in Hi; cbn [outside]; split; [lia| exact I]])
  end.
  clear HU HA HR.
  apply (munch_weaken _ ((bv_unsigned sp - 32 - UNREG_DEPTH, bv_unsigned sp) :: (EX_GREG, EX_GREG + 8) :: UW_SA)) in MU.
  2:{ unfold sub_fp. cbn [outside]. intros x (H1 & _). split; [lia| exact I]. }
  call_sp (UNREG _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _ lo).
  all: try solve [exact HUc | exact HAc | exact HRc | exact HTP | assumption | reflexivity | lia
                 | unfold HIGHMEM_LO; lia | lazymatch goal with |- @eq _ _ _ => vm_compute; reflexivity end].
  1: match goal with |- evtF _ _ _ _ => idtac | |- ?G => fail 100 "UNSOLVED-PREMISE" G end.
  try clear ST. lazymatch goal with H : stk psegsAS _ lo _ |- _ => rename H into ST end.
  steps_to (AddrAS.f___asan_unregister_elf_globals + 0x48).
  release_frame FR0 ST (bv_unsigned sp - 16). xstep. xstep. xstep.
  release_frame FR ST (bv_unsigned sp). xstep.
  finish.
Qed.

  Lemma libc_exit_finiSA : forall RNG (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z) (dso : word),
    UPRE m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.artcells m ->
    stk psegsAS m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 64 - UNREG_DEPTH -> HIGHMEM_LO <= lo ->
    bv_unsigned sp <= 2 ^ 47 ->
    rw_cells psegsAS m EX_FIN [C1 (Z_to_bv 8 0)] -> rw_cells psegsAS m EX_DSO [C8 dso] ->
    rw_cells psegsAS m EX_GREG [C8 (Z_to_bv 64 1)] -> DeflPremA.relro_noneA m -> mem_inv psegsAS m ->
    tp = Z_to_bv 64 RATP_A ->
    rng RNG lo (bv_unsigned sp - lo) -> rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    rng RNG IMGSH_LO (IMGSH_HI - IMGSH_LO) ->
    evtF psegsAS RNG
      (ret_postFSA ((bv_unsigned sp - 64 - UNREG_DEPTH, bv_unsigned sp) :: (EX_FIN, EX_FIN + 1) :: (EX_GREG, EX_GREG + 8)
                    :: UW_SA)
                  ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAS.f___libc_exit_fini) fc None m (seg_rom psegsAS)).
Proof.
  intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo dso
    HU HA ST LO HLO SPH FIN DSO GREG HR MI HTP FSTK FIMG FSH.
  destruct (exit_relroSA m HR) as (GE & GF & _ & _).
  unfold fini_arrSA, EX_DTORS_SA in GF. cbn [map app] in GF.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  pose proof HLO as HLO'. unfold HIGHMEM_LO in HLO'.
  pose proof (munch_refl [(bv_unsigned sp - 64 - UNREG_DEPTH, bv_unsigned sp); (EX_FIN, EX_FIN + 1)] m) as MU.
  pose proof (wmono_refl psegsAS m) as WM.
  Local Ltac relro_now HR MU := eapply relro_keepSA; [exact HR| exact MU| intros i Hi;
    unfold ABase.ARELRO_LO, ABase.ARELRO_HI in Hi; cbn [outside]; repeat split; try exact I; lia].
  Local Ltac closers HR MU := try solve [assumption | reflexivity | lia | unfold HIGHMEM_LO; lia
    | lazymatch goal with |- @eq _ _ _ => vm_compute; reflexivity end
    | lazymatch goal with |- DeflPremA.relro_noneA _ => relro_now HR MU end].
  Local Ltac at_call := match goal with |- evtF _ _ _ _ => idtac | |- ?G => fail 100 "UNSOLVED-PREMISE" G end.
  Local Ltac st_again ST := try clear ST; lazymatch goal with H : stk psegsAS _ _ _ |- _ => rename H into ST end.
  xstep. carve_frame 32%nat ST. steps_to (AddrAS.f___do_fini + 0).

  call_sp (do_finiSA _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _ lo dso). all: closers HR MU. 1: at_call. st_again ST.

  steps_to (AddrAS.f_zutil__asan__module_dtor + 0).
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
    assert (HUc : UPRE mc) by (eapply upre_keepSA; [exact HU| exact MU| exact WM|
      intros xq Rx N1 N2 N3; cbn [outside]; repeat split; try exact I; lia]);
    assert (HAc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.artcells mc)
      by (eapply artcells_keepSA; [exact HA| exact MU| exact WM| intros xq Hx; unfold art_addrSA in Hx; cbn [outside];
          repeat split; try exact I; lia])
  end.
  apply (munch_weaken _ ((bv_unsigned sp - 64 - UNREG_DEPTH, bv_unsigned sp) :: (EX_FIN, EX_FIN + 1)
                          :: (EX_GREG, EX_GREG + 8) :: UW_SA)) in MU.
  2:{ unfold sub_fp. cbn [outside]. intros xq (H1 & H2 & _). repeat split; try exact I; lia. }
  call_sp (dtor_firstSA _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _ lo). all: try solve [exact HUc | exact HAc]. all: closers HR MU. 1: at_call. st_again ST.
  clear HUc HAc.

  steps_to (AddrAS.f_uncompr__asan__module_dtor + 0).
  call_sp (dtor_earlySA AddrAS.f_uncompr__asan__module_dtor ltac:(cbn [In EX_DTORS_SA]; tauto) _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _ lo).
  all: closers HR MU. 1: at_call. st_again ST.
  steps_to (AddrAS.f_trees__asan__module_dtor + 0).
  call_sp (dtor_earlySA AddrAS.f_trees__asan__module_dtor ltac:(cbn [In EX_DTORS_SA]; tauto) _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _ lo).
  all: closers HR MU. 1: at_call. st_again ST.
  steps_to (AddrAS.f_inffast__asan__module_dtor + 0).
  call_sp (dtor_earlySA AddrAS.f_inffast__asan__module_dtor ltac:(cbn [In EX_DTORS_SA]; tauto) _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _ lo).
  all: closers HR MU. 1: at_call. st_again ST.
  steps_to (AddrAS.f_inftrees__asan__module_dtor + 0).
  call_sp (dtor_earlySA AddrAS.f_inftrees__asan__module_dtor ltac:(cbn [In EX_DTORS_SA]; tauto) _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _ lo).
  all: closers HR MU. 1: at_call. st_again ST.
  steps_to (AddrAS.f_infback__asan__module_dtor + 0).
  call_sp (dtor_earlySA AddrAS.f_infback__asan__module_dtor ltac:(cbn [In EX_DTORS_SA]; tauto) _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _ lo).
  all: closers HR MU. 1: at_call. st_again ST.
  steps_to (AddrAS.f_inflate__asan__module_dtor + 0).
  call_sp (dtor_earlySA AddrAS.f_inflate__asan__module_dtor ltac:(cbn [In EX_DTORS_SA]; tauto) _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _ lo).
  all: closers HR MU. 1: at_call. st_again ST.
  steps_to (AddrAS.f_gzwrite__asan__module_dtor + 0).
  call_sp (dtor_earlySA AddrAS.f_gzwrite__asan__module_dtor ltac:(cbn [In EX_DTORS_SA]; tauto) _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _ lo).
  all: closers HR MU. 1: at_call. st_again ST.
  steps_to (AddrAS.f_gzread__asan__module_dtor + 0).
  call_sp (dtor_earlySA AddrAS.f_gzread__asan__module_dtor ltac:(cbn [In EX_DTORS_SA]; tauto) _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _ lo).
  all: closers HR MU. 1: at_call. st_again ST.
  steps_to (AddrAS.f_gzlib__asan__module_dtor + 0).
  call_sp (dtor_earlySA AddrAS.f_gzlib__asan__module_dtor ltac:(cbn [In EX_DTORS_SA]; tauto) _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _ lo).
  all: closers HR MU. 1: at_call. st_again ST.
  steps_to (AddrAS.f_deflate__asan__module_dtor + 0).
  call_sp (dtor_earlySA AddrAS.f_deflate__asan__module_dtor ltac:(cbn [In EX_DTORS_SA]; tauto) _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _ lo).
  all: closers HR MU. 1: at_call. st_again ST.
  steps_to (AddrAS.f_crc32__asan__module_dtor + 0).
  call_sp (dtor_earlySA AddrAS.f_crc32__asan__module_dtor ltac:(cbn [In EX_DTORS_SA]; tauto) _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _ lo).
  all: closers HR MU. 1: at_call. st_again ST.
  steps_to (AddrAS.f_compress__asan__module_dtor + 0).
  call_sp (dtor_earlySA AddrAS.f_compress__asan__module_dtor ltac:(cbn [In EX_DTORS_SA]; tauto) _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _ lo).
  all: closers HR MU. 1: at_call. st_again ST.
  steps_to (AddrAS.f_dsl__asan__module_dtor + 0).
  call_sp (dtor_earlySA AddrAS.f_dsl__asan__module_dtor ltac:(cbn [In EX_DTORS_SA]; tauto) _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _ lo).
  all: closers HR MU. 1: at_call. st_again ST.

  steps_to (AddrAS.f___libc_exit_fini + 0x48).
  release_frame FR ST (bv_unsigned sp). xstep. xstep.
  finish.
Qed.

  Lemma exit_prefixSA : forall RNG (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo code t : Z) (dso : word),
    UPRE m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.artcells m ->
    stk psegsAS m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - EXIT_DEPTH -> HIGHMEM_LO <= lo ->
    bv_unsigned sp <= 2 ^ 47 ->
    rw_cells psegsAS m EX_TID [C4 (Z_to_bv 64 t)] -> 0 < t < 2 ^ 31 ->
    rw_cells psegsAS m EX_LOCK [C4 z64] -> rw_cells psegsAS m EX_NEEDLOCKS [C1 (Z_to_bv 8 0)] ->
    atx_cellsSA m -> rw_cells psegsAS m EX_COV [C1 (Z_to_bv 8 0)] ->
    rw_cells psegsAS m EX_FIN [C1 (Z_to_bv 8 0)] -> rw_cells psegsAS m EX_DSO [C8 dso] ->
    rw_cells psegsAS m EX_GREG [C8 (Z_to_bv 64 1)] -> DeflPremA.relro_noneA m -> mem_inv psegsAS m ->
    tp = Z_to_bv 64 RATP_A -> a0 = Z_to_bv 64 code ->
    rng RNG lo (bv_unsigned sp - lo) -> rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    rng RNG IMGSH_LO (IMGSH_HI - IMGSH_LO) ->
    evtF psegsAS RNG (exit_prefix_postSA sp gp tp s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo code m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAS.f_exit) fc None m (seg_rom psegsAS)).
Proof.
  intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo code t dso
    HU HA ST LO HLO SPH TID Ht LCK NL ATX COV FIN DSO GREG HR MI HTP HA0 FSTK FIMG FSH.
  subst a0. destruct ATX as (A1 & A2 & A3 & A4 & A5).
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  pose proof HLO as HLO'. unfold HIGHMEM_LO in HLO'.
  pose proof (munch_refl [(bv_unsigned sp - EXIT_DEPTH, bv_unsigned sp); (EX_LOCK, EX_LOCK + 4); (EX_ATX, EX_ATX + 24)] m) as MU.
  pose proof (wmono_refl psegsAS m) as WM.
  rewrite HTP. unfold RATP_A.
  xstep. carve_frame 16%nat ST.
  steps_to (AddrAS.f_exit + 0x20).
  amo_step. xstep. amo_step. xstep.
  assert (SX : sx32 (Z_to_bv 64 t) = Z_to_bv 64 t)
    by (unfold sx32; f_equal; rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.unsigned_lit by lia;
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.SysStep.swrap32_small; lia).
  assert (BT : bv_eqb (Z_to_bv 64 0) (Z_to_bv 64 t) = false)
    by (unfold bv_eqb; rewrite !unsigned_lit by lia; apply Z.eqb_neq; lia).
  rewrite SX.
  steps_to (AddrAS.f_exit + 0x38).
  try (rewrite BT; cbv iota).
  steps_to (AddrAS.f___funcs_on_exit + 0).
  call_sp (funcs_on_exitSA _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _ lo). all: try solve [unfold atx_cellsSA; repeat (split; [assumption|]); assumption]. all: closers HR MU.
  1: at_call. st_again ST.
  steps_to (AddrAS.f___libc_exit_fini + 0).
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
    assert (HUc : UPRE mc) by (eapply upre_keepSA; [exact HU| exact MU| exact WM|
      intros xq Rx N1 N2 N3; cbn [outside]; repeat split; try exact I; lia]);
    assert (HAc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.artcells mc)
      by (eapply artcells_keepSA; [exact HA| exact MU| exact WM| intros xq Hx; unfold art_addrSA in Hx; cbn [outside];
          repeat split; try exact I; lia])
  end.
  apply (munch_weaken _ ((bv_unsigned sp - EXIT_DEPTH, bv_unsigned sp) :: (EX_LOCK, EX_LOCK + 4) :: (EX_ATX, EX_ATX + 24)
                :: (EX_FIN, EX_FIN + 1) :: (EX_GREG, EX_GREG + 8) :: UW_SA)) in MU.
  2:{ unfold sub_fp. cbn [outside]. intros xq (H1 & H2 & H3 & _). repeat split; try exact I; lia. }
  call_sp (libc_exit_finiSA _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _ lo dso). all: try solve [exact HUc | exact HAc]. all: closers HR MU. 1: at_call. st_again ST.
  clear HUc HAc.
  xstep.
  finish.
Qed.



  Hypothesis SEXIT : stdio_exit_stmtSA.

  Lemma exit_specSA : forall RNG (s : PStateA) (Q : Empty_set -> PStateA -> footprint -> machine_state -> Prop)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo code : Z),
    exit_kitSA UPRE m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.artcells m -> stdout_file m (psa_so s) -> DeflPremA.relro_noneA m -> mem_inv psegsAS m ->
    stk psegsAS m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - EXIT_DEPTH -> HIGHMEM_LO <= lo ->
    bv_unsigned sp <= 2 ^ 47 ->
    tp = Z_to_bv 64 RATP_A -> a0 = Z_to_bv 64 code ->
    rng RNG lo (bv_unsigned sp - lo) -> rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    rng RNG IMGSH_LO (IMGSH_HI - IMGSH_LO) ->
    implMDA RNG (Driver.exit_model (Driver.io_S psa_so set_so_psa) code) s Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAS.f_exit) fc None m (seg_rom psegsAS)).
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
                F' (Z_to_bv 64 EX_RET) fc' None m' (seg_rom psegsAS))).
  - change (Driver.io_exit (Driver.io_S psa_so set_so_psa)) with (stdout_exit_flush psa_so set_so_psa).
    eapply implMDA_prefixSA.
    { eapply (exit_prefixSA RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                F fc m lo code t dso);
        try first [ exact HU | exact HA | exact ST | exact TID | exact Ht | exact LCK | exact NL | exact ATX | exact COV
              | exact FIN | exact DSO | exact GREG | exact HR | exact MI | exact HTP | exact HA0 | exact FSTK | exact FIMG
              | exact FSH | exact HLO | exact SPH | lia ].
      all: match goal with |- ?G => fail 100 "LEFT-PREMISE" G end. }
    intros ms' P. unfold exit_prefix_postSA in P.
    destruct P as (y5 & y6 & y7 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & F' & fc' & m'
                   & E & MU & WM & MI' & ST').
    subst ms'.
    Local Ltac trc MU WM := eapply rw_cells_transport; [eassumption | exact MU | exact WM |
      cbn [disjoint_from cells_size csize Nat.add file_cells stdin_cellsSA]; unfold ssp_guard; repeat split; lia].
    assert (NL' : rw_cells psegsAS m' EX_NEEDLOCKS [C1 (Z_to_bv 8 0)]) by trc MU WM.
    assert (OFL' : rw_cells psegsAS m' EX_OFL [C8 z64]) by trc MU WM.
    assert (SIU' : rw_cells psegsAS m' EX_STDIN_USED [C8 (Z_to_bv 64 RSTDIN_A)]) by trc MU WM.
    assert (SIN' : rw_cells psegsAS m' RSTDIN_A stdin_cellsSA) by trc MU WM.
    assert (SOU' : rw_cells psegsAS m' EX_STDOUT_USED [C8 (Z_to_bv 64 RSTDOUT)]) by trc MU WM.
    assert (SEU' : rw_cells psegsAS m' EX_STDERR_USED [C8 (Z_to_bv 64 RSTDERR)]) by trc MU WM.
    assert (GG' : rw_cells psegsAS m' ssp_guard [C8 g]) by trc MU WM.
    assert (SO1' := SO1). assert (SO3' := SO3). assert (SE' := SE).
    eapply rw_cells_transport in SO1'; [| exact MU | exact WM |
      cbn [disjoint_from cells_size csize Nat.add file_cells]; repeat split; lia].
    eapply rw_cells_transport in SO3'; [| exact MU | exact WM | cbn [disjoint_from cells_size csize Nat.add]; repeat split; lia].
    eapply rw_cells_transport in SE'; [| exact MU | exact WM |
      cbn [disjoint_from cells_size csize Nat.add file_cells]; repeat split; lia].
    assert (HR' : DeflPremA.relro_noneA m') by (eapply relro_keepSA; [exact HR| exact MU| intros i Hi;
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
    + intros [] s' RNG' ms' PO. unfold stdio_exit_postSA in PO.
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
