(*                      (                     ,                   ; api r2         , ASan+UBSan pin         , lps         ):
                                  =               r9 (                        , TOOLS         ) of the placed DUA r2 text                               (md5                                 , 0 replay
   lines): module paths D17b.DUA -> D17b.DUAU, AddrA -> AddrAU, DAImg -> DAUImg; REVIEW lines 0. The walks are kernel-checked
   against the AU image. The ASan headers follow. *)
(*                         (claim              , phase 2 FWR; RULING     names kept): r2 port of the 11-15        
   D17b/D6A/AFwriteSoA.v (replay-free) to D17b/DUA/Tr2/D6A/AFwriteSoA.v = relabel_a1 + repath_a1 (2 symbol + offset
   relabels: fwrite_unlocked, musl's alias of fwrite, as AddrAU.f_fwrite (same r2 address)), statements unchanged; one proof
   line: the return point's rewrite pattern as addr! (AddrAU.f_fwrite + 0x88) (Lib/AddrEval imported), the literal the
   stepper writes (a sum does not match a rewrite pattern). *)
(* reloc14 0f9ac73eda61af00a4a643aef6fdf17d *)
(* mmap-port (A-RT fwrite, the start of (d),           ): musl's fwrite(src, 1, n, stdout) ([a1115]) on the set-16 dsl
   ASan image, in the footprint form, stdout's FILE in either state: stdout's lock is -1, so fwrite calls
   D6A/AFwxSoA.fwritex_soA directly and returns nmemb = n (k = l). DU/F_fwrite_so_proof (the UBSan line's) on the
   footprint kit. This is REAL(fwrite), which ASan's fwrite interceptor calls. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes Decode SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_syscalls F_printf_iface F_stdio_write F_fwritex_gen F_stdout_write StdioFiles Stdio_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import MonadF RtCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import Shadow SysStepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_fwritex_stdout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import AFwxSoA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Notation mem := (word -> option byte).

Ltac if_lit :=
  lazymatch goal with
  | |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => let v := eval vm_compute in c in change c with v; cbv iota
  end.

Section CANSEC1. Context {rc : runConstT}.

Lemma bv_eqb_reflA : forall (x : word), bv_eqb x x = true.
Proof. intros x. unfold bv_eqb. apply Z.eqb_refl. Qed.

(** stack below fwrite's entry sp: its own frame 64 + __fwritex's OUT_DEPTH *)
Definition FWRITE_SO_DEPTHA : Z := 64 + OUT_DEPTH.

Section FwriteSoA.
  Context {St : Type} (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
  Hypothesis GS : forall s so, get_so (set_so so s) = so.
  Hypothesis SS : forall s so so', set_so so' (set_so so s) = set_so so' s.

  (** [fwrite(src, 1, n, stdout)] at [a1115], 1 <= n < 2^31: events and state change = Spec/Stdio.stdout_fwritex;
      returns n; fwx_so_postA's frame *)
  Theorem fwrite_soA :
    forall RNG (rs : region) (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : St) (bs : list Z) (lo : Z) (canary : word),
      stdout_file m (get_so st) ->
      bytes_at asegs m (bv_unsigned a0) (zb bs) -> Forall (fun c => 0 <= c < 256) bs -> 0 < zlength bs < 2^31 ->
      a1 = Z_to_bv 64 1 -> a2 = Z_to_bv 64 (zlength bs) -> a3 = Z_to_bv 64 RSTDOUT ->
      stk asegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - FWRITE_SO_DEPTHA) -> (GLOBALS_TOP <= lo) ->
      (bv_unsigned sp < 2^47) ->
      ssp_cells m canary -> mem_inv asegs m ->
      (bv_unsigned a0 + zlength bs <= lo \/ bv_unsigned sp <= bv_unsigned a0) ->
      (bv_unsigned a0 + zlength bs <= RSTDOUT \/ RSTDOUT + 232 <= bv_unsigned a0) ->
      (bv_unsigned a0 + zlength bs <= RSTDOUT_BUF \/ RSTDOUT_BUF + 1024 <= bv_unsigned a0) ->
      (KHIGH <= lo) -> ashenv m ->
      rclean m rs -> inreg rs (bv_unsigned a0) (zlength bs) -> rclean m RBstdout ->
      rng RNG lo (bv_unsigned sp - lo) -> rng_aimg RNG -> rng RNG (bv_unsigned a0) (zlength bs) -> rng RNG RSTDOUT 232 ->
      rng RNG RSTDOUT_BUF 1024 -> rrng RNG rs -> rrng RNG RBstdout ->
      (bv_unsigned a0 + zlength bs <= 2^47) ->
      implAM RNG (stdout_fwritex get_so set_so bs) st
            (fwx_so_postA get_so ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (bv_unsigned a0) bs lo canary m)
            (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                F (Z_to_bv 64 AddrAU.f_fwrite) fc None m (seg_rom asegs)).
  Proof.
    intros until canary. intros SOF SRC BYT LS -> -> -> ST LO GLO SP47 SSP MI SEPS1 SEPS2 SEPS3
      KH ENV RS1 IN1 RB1 RSTK RIMG RSRC RFP RBUF RSH1 RSH2 S47.
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    pose proof (bv_unsigned_in_range 64 a0) as RA0. unfold bv_modulus in RA0. cbn in RA0.
    pose proof (bytes_at_bound _ _ _ _ SRC) as BS. rewrite zb_length in BS.
    assert (LSB : length (zb bs) = length bs) by apply zb_length.
    set (S := bv_unsigned a0) in *.
    assert (EA0 : a0 = Z_to_bv 64 S) by (subst S; symmetry; apply Z_to_bv_bv_unsigned).
    assert (US : bv_unsigned (Z_to_bv 64 S) = S) by (apply unsigned_lit; clear - RA0; lia).
    unfold FWRITE_SO_DEPTHA, OUT_DEPTH, GLOBALS_TOP in *. unfold zlength in *.
    destruct SSP as [GOT GUARD]. unfold got_ssp, ssp_guard in GOT, GUARD.
    destruct SOF as (flags & mode & tail & bufbytes & FC & FL72 & BUF & BUFP & BUFL & INACT).
    pose proof (rw_cells_bound _ _ _ _ FC) as BF.
    pose proof (munch_refl [(lo, bv_unsigned sp); (RSTDOUT, RSTDOUT + 232); (RSTDOUT_BUF, RSTDOUT_BUF + 1024)] m) as MU.
    pose proof (wmono_refl asegs m) as WM.
    unfold file_cells in FC.
    rewrite EA0.
    eapply implAM_evt. 2:{ intros ms' H; exact H. } cbv beta.
    carve_frame 64%nat ST.
    step. step. step. step. step. step. step. step. do 3 step. step. step. step. if_lit.
    step. step. step.
    rewrite ?(unsigned_lit (Z.of_nat (length bs))) by (clear - LS; lia). rewrite ?(unsigned_lit 1) by lia. rewrite ?Z.mul_1_l, ?Z.mul_1_r.
    assert (ESP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -64)) = bv_unsigned sp + -64) by (apply unsigned_lit; clear - RSP LO GLO; lia).
    assert (SOF1 : stdout_file m0 (get_so st)).
    { exists flags, mode, tail, bufbytes. split; [unfold file_cells; exact FC|]. split; [exact FL72|]. split; [exact BUF|].
      split; [exact BUFP|]. split; [exact BUFL | exact INACT]. }
    xport_env ENV MU WM as ENV0. xport_reg RS1 MU WM as RS10. xport_reg RB1 MU WM as RB10.
    apply evtF_done.
    eapply implAM_post_evt''.
    { eapply (fwritex_soA get_so set_so GS SS RNG rs) with (lo := lo) (canary := canary);
        [ exact SOF1 | rewrite US; exact SRC | exact BYT | unfold zlength; clear - LS; lia
        | reflexivity | reflexivity
        | rewrite ESP; exact ST | rewrite ESP; unfold OUT_DEPTH; clear - LO; lia | unfold GLOBALS_TOP; exact GLO
        | rewrite ESP; clear - SP47; lia
        | split; [exact GOT | exact GUARD] | exact MI
        | rewrite US; rewrite ?ESP; unfold zlength; clear - SEPS1 LO; lia
        | rewrite US; unfold zlength; exact SEPS2
        | rewrite US; unfold zlength; exact SEPS3
        | exact KH | exact ENV0 | exact RS10 | rewrite US; unfold zlength; exact IN1 | exact RB10
        | rewrite ESP; solve_rng | exact RIMG | rewrite US; unfold zlength; exact RSRC | exact RFP | exact RBUF | exact RSH1 | exact RSH2
        | rewrite US; unfold zlength; exact S47 ]. }
    cbv beta. intros [] st2 ms2 PO2.
    destruct PO2 as (t0'' & t1'' & t2'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5'' & t6'' & m2 & -> & MU2 & WM2 & MI2 & ST2 & SOF2 & SSP2 & SRC2).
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
    (* the return value [k==l ? nmemb : k/size] = ((size < 1) - 1) & nmemb = nmemb *)
    replace (Z.land (bv_unsigned (Z_to_bv 64 (bv_unsigned (v_sltiu (Z_to_bv 64 1) 1) + -1)))
                    (bv_unsigned (Z_to_bv 64 (Z.of_nat (length bs))))) with (Z.of_nat (length bs)).
    2:{ replace (bv_unsigned (Z_to_bv 64 (bv_unsigned (v_sltiu (Z_to_bv 64 1) 1) + -1))) with (Z.ones 64) by (vm_compute; reflexivity).
        rewrite (unsigned_lit (Z.of_nat (length bs))) by (clear - LS; lia).
        rewrite Z.land_comm, Z.land_ones by (clear; lia). rewrite Z.mod_small by (clear - LS; lia). reflexivity. }
    rewrite US in SRC2.
    apply evtF_done. unfold fwx_so_postA.
    do 14 eexists. exists m2.
    split; [reflexivity|].
    split. { apply (munch_trans _ m m0 m2).
             - eapply munch_weaken; [| exact MU]. unfold sub_fp; cbn [outside]; clear - LO GLO RSP; intros; lia.
             - eapply munch_weaken; [| exact MU2]. unfold sub_fp; cbn [outside]; clear - LO GLO RSP; intros; lia. }
    split. { eapply wmono_trans; [exact WM | exact WM2]. }
    split; [exact MI2|]. split; [exact ST2|]. split; [exact SOF2|]. split; [exact SSP2 | exact SRC2].
  Qed.
End FwriteSoA.
End CANSEC1.
