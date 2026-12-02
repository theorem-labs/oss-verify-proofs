(*                      (                     M3, helper of           (the             via                   ;                        ); api r2
           , ASan+UBSan pin 82286177, lps         ): D17b/DUAU/Tr2/Sp/A_stdioExitA.v =               r14 (                         ,
   TOOLS         ) of the placed DUA r2 text                                (md5                                 , 0 replay lines): module paths D17b.DUA -> D17b.DUAU, AddrA ->
   AddrAU, DAImg -> DAUImg; REVIEW lines 0; word sweep of their d_ words on both ELFs (                    , the 4 M3 texts together): 1 RELOC, 2 BSS, 0 DIFFERENT. The walks are kernel-checked against the AU image (the cold build). The ASan headers
   follow. *)
(*            (SEXIT,           ;          ): ExitA.stdio_exit_stmtA, musl's __stdio_exit on the dsl ASan image
   (AddrAU.f___stdio_exit) in the footprint form, the twin of                                   r1 (set 17): every code
   and data address through its AddrA name (or a lazymatch on the computed literal), none written as a number. r2
   (          , route 2): ExitA r4's statement, no extra footprint premise. The code is P's but for the pc-relative
   offsets; __stdin_used is the real stdin FILE here (lock -1, wpos = wbase, rpos = rend, so close_file does nothing),
   stdout is flushed through f->write(f, 0, 0) (AsanW/F_stdout_write.stdout_writefn_spec) iff wpos != wbase, stderr
   is unbuffered. __ofl_lock -> __lock returns at once (need_locks = 0) and the open-file list is empty. The callees'
   canary reads __stack_chk_guard through its .got slot (F_syscalls.got_ssp), RELRO bytes the rw- segment backs. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AImg F_syscalls MonadF F_stdout_write F_fwritex_stdout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflPremA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import SysStepF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ExitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Module SW := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_stdout_write.
Module MF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.MonadF.

(** the .got slot of __stack_chk_guard (RELRO, in the rw- segment seg2): the image's word, writable *)
Lemma got_ssp_rwA : forall (m : mem), DeflPremA.relro_noneA m ->
  rw_cells psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_syscalls.got_ssp
    [C8 (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_syscalls.ssp_guard)].
Proof.
  intros m HR. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_syscalls.got_ssp,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_syscalls.ssp_guard. split.
  - apply ro_cells_relroA; [exact HR| | | cbn; tauto| vm_compute; reflexivity];
      unfold ABase.ARELRO_LO, ABase.ARELRO_HI; cbn; lia.
  - split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. unfold wview.
    rewrite HR by (unfold ABase.ARELRO_LO, ABase.ARELRO_HI; lia).
    assert (Ei : i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7) by lia.
    destruct Ei as [ -> | [ -> | [ -> | [ -> | [ -> | [ -> | [ -> | -> ]]]]]]]; vm_compute; discriminate.
Qed.

(** an implAM proof over PStateA is an implMDA proof whose post ignores the final footprint *)
Lemma implMDA_of_AM : forall {rc : runConstT} {A} RNG (c : Monad.M PStateA A) (s : PStateA)
    (Q : A -> PStateA -> footprint -> machine_state -> Prop) ms,
  MF.implAM RNG c s (fun a s' ms' => Q a s' RNG ms') ms -> implMDA RNG c s Q ms.
Proof.
  intros rc A RNG c s Q ms H. unfold implMDA. unfold MF.implAM in H. eapply implF_epost_mono; [exact H|].
  intros [a s'] RNG' ms' [-> H']. exact H'.
Qed.

(** F_SVB (64) is clear when F_NOWR | F_SVB (72) is *)
Lemma flags64_of72 : forall flags : word, Z.land (bv_unsigned flags) 72 = 0 -> Z.land (bv_unsigned flags) 64 = 0.
Proof.
  intros flags FL72. apply Z.bits_inj'. intros i Hi. rewrite Z.land_spec, Z.bits_0.
  destruct (Z.eq_dec i 6) as [->|NE].
  - pose proof (f_equal (fun z => Z.testbit z 6) FL72) as T. cbn beta in T. rewrite Z.land_spec, Z.bits_0 in T.
    change (Z.testbit 64 6) with true. change (Z.testbit 72 6) with true in T. exact T.
  - change 64 with (2 ^ 6). rewrite Z.pow2_bits_eqb by lia.
    destruct (Z.eqb_spec 6 i); [lia|]. apply Bool.andb_false_r.
Qed.

Section SExitA. Context {rc : runConstT}.

  (** r2 (route 2,                 ): ExitA r4's stdio_exit_stmtA itself. musl's f->write(f, 0, 0) hands writev the
      iovec {0, 0}; SW.stdout_writefn_spec_e takes [s = [] \/ rng RNG S (zlength s)], here the left case *)
  Theorem stdio_exit_proofA : stdio_exit_stmtA.
  Proof.
    unfold stdio_exit_stmtA.
    intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo s
      guard ST LO HL SP47 NL OFL SIU SIN SOU SEU SOF SEF REL GUARD MI -> RSTK RIMG.
    pose proof (got_ssp_rwA m REL) as GOT.
    destruct SOF as (flags & mode & tail & bufbytes & FC & FL72 & BUF & BUFP & BUFL & INACT).
    destruct SEF as (eflags & emode & ee & ewend & etail & EFC).
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    unfold HIGHMEM_LO in HL. unfold stdin_cellsA in SIN. unfold ssp_guard in GUARD.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_syscalls.got_ssp,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_syscalls.ssp_guard in GOT.
    assert (ESP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -16)) = bv_unsigned sp + -16) by (apply unsigned_lit; lia).
    assert (LTB : forall l : list Z, length (to_bytes l) = length l) by (intros l; unfold to_bytes; apply length_map).
    apply implMDA_of_AM. unfold stdout_exit_flush. apply (MF.implAM_rdso psa_so).
    remember (psa_so s) as so eqn:ESO.
    unfold file_cells in FC, EFC.
    pose proof (munch_refl [(bv_unsigned sp - 160, bv_unsigned sp); (RSTDOUT, RSTDOUT + 232);
                            (RSTDOUT_BUF, RSTDOUT_BUF + 1024)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    destruct (0 <? zlength (so_buf so)) eqn:CF.
    - (* something buffered: wpos != wbase, f->write(f, 0, 0) *)
      pose proof (proj1 (Z.ltb_lt _ _) CF) as CF'.
      assert (ACT : so_active so = true).
      { destruct (so_active so) eqn:E; [reflexivity|]. exfalso. rewrite (INACT eq_refl) in CF'. unfold zlength in CF'.
        cbn in CF'. lia. }
      rewrite ACT in FC.
      apply MF.implAM_from_evt. change AImg.asegs with psegs.
      (* prologue; __ofl_lock -> __lock (need_locks = 0); ofl_head = 0; close_file(stdin): nothing *)
      xstep. carve_frame 16%nat ST.
      steps_to (AddrAU.f___ofl_lock + 0). xstep. carve_frame 16%nat ST.
      steps_to (AddrAU.f___ofl_lock + 0x28). release_frame FR0 ST (bv_unsigned sp + -16).
      (* close_file(stdout): lock -1; wpos != wbase: the write call *)
      steps_to (AddrAU.f___stdio_exit + 0xac). xstep.
      rewrite (ret_pc_even _) by (destruct (so_first so); first [lia | reflexivity]).
      lazymatch goal with |- context [Z_to_bv 64 (if so_first so then ?x else ?y)] =>
        replace (Z_to_bv 64 (if so_first so then x else y) : word) with (Z_to_bv 64 (SW.wfn_of (psa_so s)) : word)
          by (rewrite <- ESO; reflexivity)
      end.
      apply evtF_done.
      eapply MF.implAM_post_evt'.
      { eapply (SW.stdout_writefn_spec_e psa_so set_so_psa (fun s0 v => psa_get_set v s0)
                  (fun s0 v w => psa_set_set w v s0) RNG)
          with (lo := lo) (S := 0) (s := []) (flags := flags) (mode := mode) (tail := tail) (canary := guard);
          [ rewrite <- ESO; exact ACT
          | unfold SW.stdout_cells, SW.wfn_of, SW.lbf_of; rewrite <- ESO; exact FC
          | exact (flags64_of72 flags FL72)
          | rewrite <- ESO; eapply F_fwritex_stdout.CB_prefix_bytes_at; [exact BUF| rewrite LTB; exact BUFP]
          | rewrite <- ESO; exact BUFL
          | split; [lia|]; split; [cbn; lia|]; intros i Hi; cbn in Hi; lia
          | reflexivity | reflexivity | reflexivity
          | rewrite ESP; exact ST | rewrite ESP; unfold SW.STDOUT_WRITE_DEPTH; lia | lia
          | split; [exact GOT | exact GUARD] | exact MI
          | lia | unfold zlength; cbn; lia
          | left; reflexivity
          | rewrite ESP; eapply rng_sub; [exact RSTK| lia| lia]
          | left; reflexivity | exact RIMG
          | rewrite ESP; lia | unfold zlength; cbn; lia ]. }
      cbv beta. intros [] st2 ms2 PO2.
      destruct PO2 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m2 & -> & MU2
                       & WM2 & MI2 & ST2 & FC2 & SSP2 & ->).
      change AImg.asegs with psegs in *. clear SSP2.
      rewrite ESP in MU2, ST2. unfold SW.STDOUT_WRITE_DEPTH in MU2. rewrite <- ESO in FC2 |- *.
      lazymatch goal with |- context [ret_pc (Z_to_bv 64 ?n)] =>
        replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; apply ret_pc_even; [lia| reflexivity])
      end.
      transport_after_call psegs m1 m2 MU2 WM2. clear MU2 WM2.
      unfold SW.stdout_cells, SW.wfn_of, SW.lbf_of, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.StdioFiles.file_cells in FC2.
      cbn [SW.so_after so_active so_buf so_first so_lbf_nl] in FC2.
      unfold zlength in FC2. cbn [length Z.of_nat] in FC2. rewrite Z.add_0_r in FC2.
      (* rpos = rend; close_file(stderr): unbuffered, lock -1, wpos = wbase, rpos = rend; the epilogue *)
      steps_to (AddrAU.f___stdio_exit + 0x194). xstep. xstep.
      release_frame FR ST2 (bv_unsigned sp). repeat xstep.
      apply evtF_done. unfold stdio_exit_postA.
      do 15 eexists. exists (SW.so_after so). eexists.
      split; [cbv delta [mkR]; reflexivity|].
      split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [assumption|]. split; [reflexivity|].
      split.
      { exists flags, mode, tail, bufbytes. cbn [SW.so_after so_active so_buf so_first so_lbf_nl].
        split; [exact FC2|]. split; [exact FL72|]. split; [exact BUF|]. split; [reflexivity|].
        split; [unfold zlength; cbn; lia|]. intros X; discriminate X. }
      split; [reflexivity|].
      exists eflags, emode, ee, ewend, etail; exact EFC.
    - (* nothing buffered: wpos = wbase, no call *)
      pose proof (proj1 (Z.ltb_ge _ _) CF) as CF'.
      assert (E0 : so_buf so = []).
      { destruct (so_buf so); [reflexivity|]. exfalso. unfold zlength in CF'. cbn [length] in CF'. lia. }
      rewrite E0 in FC. unfold zlength in FC. cbn [length Z.of_nat] in FC. rewrite Z.add_0_r in FC.
      apply MF.implAM_ret. change AImg.asegs with psegs.
      destruct (so_active so) eqn:ACT; cbv iota in FC.
      all: xstep; carve_frame 16%nat ST.
      all: steps_to (AddrAU.f___ofl_lock + 0); xstep; carve_frame 16%nat ST.
      all: steps_to (AddrAU.f___ofl_lock + 0x28); release_frame FR0 ST (bv_unsigned sp + -16).
      (*     (         ): one sentence per so_active case (was one 1.9-2.0 s sentence over both) *)
      2: (steps_to (AddrAU.f___stdio_exit + 0x194); xstep; xstep).
      1: (steps_to (AddrAU.f___stdio_exit + 0x194); xstep; xstep).
      all: release_frame FR ST (bv_unsigned sp); repeat xstep.
      all: apply evtF_done; unfold stdio_exit_postA.
      all: do 15 eexists; exists so; eexists.
      all: split; [cbv delta [mkR]; reflexivity|].
      all: split; [exact MU|]; split; [exact WM|]; split; [assumption|]; split; [assumption|].
      all: split; [rewrite ESO, psa_set_get; reflexivity|].
      all: split; [exists flags, mode, tail, bufbytes; rewrite E0, ACT;
                   split; [exact FC|]; split; [exact FL72|]; split; [exact BUF|]; split; [reflexivity|];
                   split; [unfold zlength; cbn; lia|]; intros _; reflexivity|].
      all: split; [exact E0|].
      all: exists eflags, emode, ee, ewend, etail; exact EFC.
  Qed.
End SExitA.

Print Assumptions stdio_exit_proofA.
