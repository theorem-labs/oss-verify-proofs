(*            (shared C5               , rules               ):                              ,                 11-15 text                       (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* RETARGET (         ,           ,                 ):                (         ) with the AddrA qualifier; AUTO AddrAU.f_fwrite (line 66); REVIEW line 107 -> (addr! (AddrAU.f_fwrite + 0x88)) in a ret_pc_even rewrite. Code offsets are kept because             marks the function equal (api-driver.asan vs 17b); data values by the       lemma / definition they meet (Stdio_kit.ashsafe_cons_high, AsanW/F_syscalls got_ssp / ssp_guard). Lib/AddrEval imported for addr! (and D17b.DUA.AddrA required). (Line numbers as in the retarget_r5 report.) Relabel otherwise: the statements are the 11-15 ones with r2 values. *)
(* reloc14 e169291b3bdaace86755eddcb4a71456 *)
(*         (B7 AFWR,           , DEV): musl's fwrite(src, len, 1, stderr) (AddrAU.f_fwrite) on the set-16 dsl ASan image, in the
   footprint form, stderr's FILE in either state of DUA/StderrW0A.stderr_wfile0A: stderr's lock is -1, so fwrite calls
   D6A/AFwxSeA.fwritex_seA directly (l = len * 1), and returns nmemb = 1 when __fwritex wrote all l bytes. D6A/AFwriteSoA's
   walk (stdout: fwrite(src, 1, n, stdout)) with the size and the count swapped, as main's three fwrite diagnostics
   call it. This is REAL(fwrite), which ASan's fwrite interceptor calls. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes Decode SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_syscalls. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_printf_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_stdio_write. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_fwritex_gen. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_stdout_write. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import StdioFiles. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import Stdio_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import MonadF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import RtCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import Shadow SysStepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_fwritex_stdout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import AFwriteSoA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import AFwxSeA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Notation mem := (word -> option byte).

Ltac if_litE :=
  lazymatch goal with
  | |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => let v := eval vm_compute in c in change c with v; cbv iota
  end.

Section CANSEC1. Context {rc : runConstT}.

(** stack below fwrite's entry sp: its own frame 64 + __fwritex's OUT_DEPTH *)
Definition FWRITE_SE_DEPTHA : Z := 64 + OUT_DEPTH.

Section FwriteSeA.
  Context {St : Type}.

  (** [fwrite(src, len, 1, stderr)] at AddrAU.f_fwrite, 1 <= len < 2^31: events = Spec/Stdio.stdio_write 2 [] bs; returns 1;
      fwx_se_postA's frame *)
  Theorem fwrite_seA :
    forall RNG (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : St) (bs : list Z) (lo : Z) (canary : word)
           (flags mode : word) (e wend : Z) (tail : list byte),
      rw_cells asegs m RSTDERR (file_cells flags wend e e F_STDIO_WRITE RSTDERR_BUF 0 2 mode 0xffffffff tail) ->
      Z.land (bv_unsigned flags) 40 = 0 -> (wend = 0 \/ (wend = RSTDERR_BUF /\ e = RSTDERR_BUF)) -> 0 <= e < 2^63 ->
      bytes_at asegs m (bv_unsigned a0) (zb bs) -> Forall (fun c => 0 <= c < 256) bs -> 0 < zlength bs < 2^31 ->
      a1 = Z_to_bv 64 (zlength bs) -> a2 = Z_to_bv 64 1 -> a3 = Z_to_bv 64 RSTDERR ->
      stk asegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - FWRITE_SE_DEPTHA) -> (GLOBALS_TOP <= lo) ->
      (bv_unsigned sp < 2^47) ->
      ssp_cells m canary -> mem_inv asegs m ->
      (bv_unsigned a0 + zlength bs <= lo \/ bv_unsigned sp <= bv_unsigned a0) ->
      (bv_unsigned a0 + zlength bs <= RSTDERR \/ RSTDERR + 232 <= bv_unsigned a0) ->
      rng RNG lo (bv_unsigned sp - lo) -> rng_aimg RNG -> rng RNG (bv_unsigned a0) (zlength bs) ->
      (bv_unsigned a0 + zlength bs <= 2^47) ->
      implAM RNG (stdio_write (St:=St) 2 [] bs) st
            (fwx_se_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc flags tail 1 lo canary m st)
            (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                F (Z_to_bv 64 AddrAU.f_fwrite) fc None m (seg_rom asegs)).
  Proof.
    intros until tail. intros FC FL40 WST E63 SRC BYT LS -> -> -> ST LO GLO SP47 SSP MI SEPS1 SEPS2 RSTK RIMG RSRC S47.
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    pose proof (bv_unsigned_in_range 64 a0) as RA0. unfold bv_modulus in RA0. cbn in RA0.
    pose proof (bytes_at_bound _ _ _ _ SRC) as BS. rewrite zb_length in BS.
    assert (LSB : length (zb bs) = length bs) by apply zb_length.
    set (S := bv_unsigned a0) in *.
    assert (EA0 : a0 = Z_to_bv 64 S) by (subst S; symmetry; apply Z_to_bv_bv_unsigned).
    assert (US : bv_unsigned (Z_to_bv 64 S) = S) by (apply unsigned_lit; clear - RA0; lia).
    unfold FWRITE_SE_DEPTHA, OUT_DEPTH, GLOBALS_TOP in *. unfold zlength in *.
    destruct SSP as [GOT GUARD]. unfold got_ssp, ssp_guard in GOT, GUARD.
    pose proof (rw_cells_bound _ _ _ _ FC) as BF.
    pose proof (munch_refl [(lo, bv_unsigned sp); (RSTDERR, RSTDERR + 232)] m) as MU.
    pose proof (wmono_refl asegs m) as WM.
    unfold file_cells in FC.
    rewrite EA0.
    eapply implAM_evt. 2:{ intros ms' H; exact H. } cbv beta.
    carve_frame 64%nat ST.
    do 4 step. do 4 step. do 3 step. step. step. step. if_litE.
    step. step. step.
    rewrite ?(unsigned_lit (Z.of_nat (length bs))) by (clear - LS; lia). rewrite ?(unsigned_lit 1) by lia. rewrite ?Z.mul_1_l, ?Z.mul_1_r.
    assert (ESP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -64)) = bv_unsigned sp + -64) by (apply unsigned_lit; clear - RSP LO GLO; lia).
    apply evtF_done.
    eapply implAM_post_evt''.
    { eapply (fwritex_seA RNG) with (lo := lo) (canary := canary) (flags := flags) (mode := mode) (e := e) (wend := wend) (tail := tail);
        [ unfold file_cells; exact FC | exact FL40 | exact WST | exact E63
        | rewrite US; exact SRC | exact BYT | unfold zlength; clear - LS; lia
        | reflexivity | reflexivity
        | rewrite ESP; exact ST | rewrite ESP; unfold OUT_DEPTH; clear - LO; lia | unfold GLOBALS_TOP; exact GLO
        | rewrite ESP; clear - SP47; lia
        | split; [exact GOT | exact GUARD] | exact MI
        | rewrite US; rewrite ?ESP; unfold zlength; clear - SEPS1 LO; lia
        | rewrite US; unfold zlength; exact SEPS2
        | rewrite ESP; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub'; [exact RSTK| lia] | exact RIMG
        | rewrite US; unfold zlength; exact RSRC
        | rewrite US; unfold zlength; exact S47 ]. }
    cbv beta. intros [] st2 ms2 PO2.
    destruct PO2 as (t0'' & t1'' & t2'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5'' & t6'' & md2 & m2 & -> & MU2 & WM2
                     & MI2 & ST2 & FC2 & SSP2 & ->).
    rewrite ESP in MU2, ST2.
    rewrite (ret_pc_even (addr! (AddrAU.f_fwrite + 0x88))) by (cbn; lia).
    match type of FR with rw_cells _ _ _ ?cs =>
      assert (FR2 : rw_cells asegs m2 (bv_unsigned sp + -64) cs)
        by (eapply (rw_cells_transport asegs _ m0 m2); [exact FR | exact MU2 | exact WM2 | cbn; clear - LO GLO RSP; lia]) end.
    clear FR.
    (* back in fwrite: k == l, return nmemb; epilogue *)
    step. step. unfold zlength. rewrite (bv_eqb_reflA (Z_to_bv 64 (Z.of_nat (length bs)))). cbv iota.
    do 4 step.
    do 9 step.
    release_frame FR2 ST2 (bv_unsigned sp).
    (* the return value [k==l ? nmemb : k/size] = ((size < 1) - 1) & nmemb = nmemb = 1, size = len >= 1 *)
    replace (Z.land (bv_unsigned (Z_to_bv 64 (bv_unsigned (v_sltiu (Z_to_bv 64 (Z.of_nat (length bs))) 1) + -1))) 1) with 1.
    2:{ unfold v_sltiu. rewrite (unsigned_lit (Z.of_nat (length bs))) by (clear - LS; lia). change (bv_wrap 64 1) with 1.
        destruct (Z.ltb_spec (Z.of_nat (length bs)) 1) as [L1|L1]; [clear - LS L1; lia|]. vm_compute. reflexivity. }
    apply evtF_done. unfold fwx_se_postA.
    do 15 eexists. exists m2.
    split; [reflexivity|].
    split. { apply (munch_trans _ m m0 m2).
             - eapply munch_weaken; [| exact MU]. unfold sub_fp; cbn [outside]; clear - LO GLO RSP; intros; lia.
             - eapply munch_weaken; [| exact MU2]. unfold sub_fp; cbn [outside]; clear - LO GLO RSP; intros; lia. }
    split. { eapply wmono_trans; [exact WM | exact WM2]. }
    split; [exact MI2|]. split; [exact ST2|]. split; [exact FC2|]. split; [exact SSP2| reflexivity].
  Qed.
End FwriteSeA.
End CANSEC1.
