(*            (shared C5               , rules               ):                           ,                 11-15 text                    (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* RETARGET (         ,           ,                 ):                (         ) with the AddrA qualifier; AUTO the call target AddrAU.f___fwritex (line 158); REVIEW line 98 -> F (Z_to_bv 64 (AddrAU.f___fwritex + 0x34)); REVIEW line 189 -> (addr! (AddrAU.f___fwritex + 0xbc)) in a ret_pc_even rewrite. Code offsets are kept because             marks the function equal (api-driver.asan vs 17b); data values by the       lemma / definition they meet (Stdio_kit.ashsafe_cons_high, AsanW/F_syscalls got_ssp / ssp_guard). Lib/AddrEval imported for addr! (and D17b.DUA.AddrA required). (Line numbers as in the retarget_r5 report.) Relabel otherwise: the statements are the 11-15 ones with r2 values. *)
(* reloc14 f371c71d89b21d16c4d40567754240e1 *)
(*         (B7 AFWR,           , DEV): musl's __fwritex(s, l, stderr) (AddrAU.f___fwritex) on the set-16 dsl ASan image, in the
   footprint form, with stderr's FILE in either state DUA/StderrW0A.stderr_wfile0A allows: write mode off (wend = 0, so
   __towrite runs first, D6A/ATowriteA) or at its zero-size buffer (wend = wpos = wbase = buf). stderr's buf_size is 0,
   so the data never fits: the tail call f->write = __stdio_write(f, s, l) with an empty buffer is
   Spec/Stdio.stdio_write 2 [] bs, which is Driver.s_diag's stderr_fwrite. This is D6A/AFwxSoA's walk (fwritex_soA's
   entry, fwx_nofit_jA's tail call) with AsanW/F_stdio_write.stdio_write_spec where stdout has its own write. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ATowriteA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import AFwxSoA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Notation mem := (word -> option byte).

Section CANSEC1. Context {rc : runConstT}.

Lemma land8_of_land40A : forall f, Z.land f 40 = 0 -> Z.land f 8 = 0.
Proof.
  intros f H. apply Z.bits_inj'. intros i Hi. rewrite Z.land_spec, Z.bits_0.
  destruct (Z.eq_dec i 3) as [->|NE].
  - pose proof (f_equal (fun z => Z.testbit z 3) H) as T. cbn beta in T. rewrite Z.land_spec, Z.bits_0 in T.
    change (Z.testbit 8 3) with true. change (Z.testbit 40 3) with true in T. exact T.
  - change 8 with (2^3). rewrite Z.pow2_bits_eqb by lia. destruct (Z.eqb_spec 3 i); [lia|]. apply Bool.andb_false_r.
Qed.

Lemma bytes_at_nilA : forall (m : mem) a, 0 <= a <= 2^64 -> bytes_at asegs m a (to_bytes []).
Proof. intros m a Ha. split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. lia. Qed.

Section FwxSeA.
  Context {St : Type}.

  (** what [__fwritex(s, l, stderr)] leaves: returns l; the stack below sp and stderr's FILE may have changed; the FILE
      is at its zero-size buffer (the form stderr_wfile0A's second case) *)
  Definition fwx_se_postA (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (flags : word) (tail : list byte) (l lo : Z) (canary : word) (m0 : mem) (st : St) : unit -> St -> machine_state -> Prop :=
    fun _ st' ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (mode : word) (m' : mem),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 l) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom asegs)
      /\ munch [(lo, bv_unsigned sp); (RSTDERR, RSTDERR + 232)] m0 m'
      /\ wmono asegs m0 m' /\ mem_inv asegs m'
      /\ stk asegs m' lo (bv_unsigned sp)
      /\ rw_cells asegs m' RSTDERR (file_cells flags RSTDERR_BUF RSTDERR_BUF RSTDERR_BUF F_STDIO_WRITE RSTDERR_BUF 0 2 mode
                                      0xffffffff tail)
      /\ ssp_cells m' canary /\ st' = st.

  Lemma fwx_se_postA_back : forall ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc flags tail l lo canary (m mj : mem) st
      u st' ms',
    munch [(lo, bv_unsigned sp); (RSTDERR, RSTDERR + 232)] m mj -> wmono asegs m mj ->
    fwx_se_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc flags tail l lo canary mj st u st' ms' ->
    fwx_se_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc flags tail l lo canary m st u st' ms'.
  Proof.
    intros until ms'. intros MU WM PO.
    destruct PO as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & md & m' & E & MU' & WM' & REST).
    exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', md, m'.
    split; [exact E|]. split; [eapply munch_trans; [exact MU | exact MU']|]. split; [eapply wmono_trans; [exact WM | exact WM']|].
    exact REST.
  Qed.

  (** from the join (AddrAU.f___fwritex + 0x34) with write mode on at the zero-size buffer: no room, the tail call f->write(f, s, l) *)
  Lemma fwx_join_seA :
    forall RNG (x1 ra sp gp tp t0 t1 t2 s0 s1 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x19 x20 x21 : word)
           (j8 : list byte) (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : St)
           (flags mode : word) (tail : list byte) (bs : list Z) (S lo : Z) (canary : word),
      rw_cells asegs m RSTDERR (file_cells flags RSTDERR_BUF RSTDERR_BUF RSTDERR_BUF F_STDIO_WRITE RSTDERR_BUF 0 2 mode
                                  0xffffffff tail) ->
      rw_cells asegs m (bv_unsigned sp + -64) [CB 8 j8; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
      bytes_at asegs m S (zb bs) -> Forall (fun c => 0 <= c < 256) bs -> 0 < zlength bs < 2^31 ->
      stk asegs m lo (bv_unsigned sp + -64) -> (lo <= bv_unsigned sp - OUT_DEPTH) -> (GLOBALS_TOP <= lo) ->
      (bv_unsigned sp < 2^47) ->
      ssp_cells m canary -> mem_inv asegs m ->
      (S + zlength bs <= lo \/ bv_unsigned sp <= S) ->
      (S + zlength bs <= RSTDERR + 32 \/ RSTDERR + 64 <= S) ->
      rng RNG lo (bv_unsigned sp - lo) -> rng_aimg RNG -> rng RNG S (zlength bs) ->
      (S + zlength bs <= 2^47) -> (0 <= S < 2^64) ->
      implAM RNG (stdio_write (St:=St) 2 [] bs) st
            (fwx_se_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc flags tail (zlength bs) lo canary m st)
            (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 RSTDERR) (Z_to_bv 64 (zlength bs)) a0
                     (Z_to_bv 64 RSTDERR_BUF) a2 a3 a4 a5 a6 a7 (Z_to_bv 64 S) x19 x20 x21 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                F (Z_to_bv 64 (AddrAU.f___fwritex + 0x34)) fc None m (seg_rom asegs)).
  Proof.
    intros until canary. intros FC FR SRC BYT LS ST LO GLO SPHI SSP MI SEPS1 SEPS2 RSTK RIMG RSRC S47 RA0.
    pose proof SSP as SSP0. destruct SSP as [GOT GUARD]. unfold got_ssp, ssp_guard in GOT, GUARD.
    pose proof (bytes_at_bound _ _ _ _ SRC) as BS. rewrite zb_length in BS.
    assert (LSB : length (zb bs) = length bs) by apply zb_length.
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    assert (RFP : rng RNG RSTDERR 232) by (eapply rng_sub'; [exact RIMG| lia]).
    assert (RBF : rng RNG RSTDERR_BUF 0) by (eapply rng_sub'; [exact RIMG| lia]).
    unfold OUT_DEPTH, GLOBALS_TOP in *. unfold zlength in *. unfold file_cells in FC.
    pose proof (munch_refl [(lo, bv_unsigned sp); (RSTDERR, RSTDERR + 232)] m) as MU.
    pose proof (wmono_refl asegs m) as WM.
    eapply implAM_evt.
    { eapply (fwx_nofit_jA RNG) with (lo := lo); [exact FR | exact FC | lia | lia | lia | lia | lia | reflexivity
        | exact ST | lia | lia | exact MI | lia | lia | exact RSTK | exact RFP]. }
    cbv beta. intros ms1 PO.
    destruct PO as (t0' & t2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m1 & -> & MU1 & WM1 & MI1 & ST1).
    transport_after_call asegs m m1 MU1 WM1.
    eapply implAM_mono.
    { eapply (stdio_write_spec RNG) with (lo := lo) (S := S) (flags := flags) (mode := mode) (tail := tail) (canary := canary)
        (B := RSTDERR_BUF) (bufsize := 0) (buf := []) (Fp := RSTDERR) (wend := RSTDERR_BUF) (wfn := F_STDIO_WRITE) (fd := 2)
        (lbf := 0xffffffff).
      all: first [ exact FC | (apply bytes_at_nilA; lia) | (rewrite <- zb_to_bytes; exact SRC) | reflexivity
                 | exact ST1 | (split; [exact GOT | exact GUARD]) | exact MI1
                 | exact RSTK | exact RFP | exact RBF | exact RSRC | exact RIMG | exact SPHI
                 | (left; reflexivity) | (right; unfold zlength; split; lia)
                 | (unfold STDIO_WRITE_DEPTH; lia) | lia | (unfold zlength; lia) | (cbn; lia)
                 | (unfold GLOBALS_TOP; lia) | (unfold got_ssp, ssp_guard; lia) ]. }
    cbv beta. intros [] st' ms' PO.
    destruct PO as (t0'' & t1'' & t2'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5'' & t6'' & m2 & -> & MU2 & WM2
                    & MI2 & ST2 & FC2 & SSP2 & ->).
    unfold STDIO_WRITE_DEPTH in MU2.
    unfold fwx_se_postA. exists t0'', t1'', t2'', a1'', a2'', a3'', a4'', a5'', a6'', a7'', t3'', t4'', t5'', t6'', mode, m2.
    split; [unfold zlength; reflexivity|].
    split. { apply (munch_trans _ m m1 m2).
             - eapply munch_weaken; [| exact MU1]. unfold sub_fp; cbn [outside]; intros; lia.
             - eapply munch_weaken; [| exact MU2]. unfold sub_fp; cbn [outside]; intros; lia. }
    split. { eapply wmono_trans; [exact WM1 | exact WM2]. }
    split; [exact MI2|]. split; [exact ST2|]. split; [exact FC2|]. split; [exact SSP2| reflexivity].
  Qed.

  (** [__fwritex(s, l, stderr)] from its ENTRY, stderr's FILE in either state of stderr_wfile0A *)
  Theorem fwritex_seA :
    forall RNG (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : St) (bs : list Z) (lo : Z) (canary : word)
           (flags mode : word) (e wend : Z) (tail : list byte),
      rw_cells asegs m RSTDERR (file_cells flags wend e e F_STDIO_WRITE RSTDERR_BUF 0 2 mode 0xffffffff tail) ->
      Z.land (bv_unsigned flags) 40 = 0 -> (wend = 0 \/ (wend = RSTDERR_BUF /\ e = RSTDERR_BUF)) -> 0 <= e < 2^63 ->
      bytes_at asegs m (bv_unsigned a0) (zb bs) -> Forall (fun c => 0 <= c < 256) bs -> 0 < zlength bs < 2^31 ->
      a1 = Z_to_bv 64 (zlength bs) -> a2 = Z_to_bv 64 RSTDERR ->
      stk asegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - OUT_DEPTH) -> (GLOBALS_TOP <= lo) ->
      (bv_unsigned sp < 2^47) ->
      ssp_cells m canary -> mem_inv asegs m ->
      (bv_unsigned a0 + zlength bs <= lo \/ bv_unsigned sp <= bv_unsigned a0) ->
      (bv_unsigned a0 + zlength bs <= RSTDERR \/ RSTDERR + 232 <= bv_unsigned a0) ->
      rng RNG lo (bv_unsigned sp - lo) -> rng_aimg RNG -> rng RNG (bv_unsigned a0) (zlength bs) ->
      (bv_unsigned a0 + zlength bs <= 2^47) ->
      implAM RNG (stdio_write (St:=St) 2 [] bs) st
            (fwx_se_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc flags tail (zlength bs) lo canary m st)
            (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                F (Z_to_bv 64 AddrAU.f___fwritex) fc None m (seg_rom asegs)).
  Proof.
    intros until tail. intros FC FL40 WST E63 SRC BYT LS -> -> ST LO GLO SPHI SSP MI SEPS1 SEPS2 RSTK RIMG RSRC S47.
    pose proof SSP as SSP0. destruct SSP as [GOT GUARD]. unfold got_ssp, ssp_guard in GOT, GUARD.
    unfold OUT_DEPTH, GLOBALS_TOP in *.
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    pose proof (bv_unsigned_in_range 64 a0) as RA0. unfold bv_modulus in RA0. cbn in RA0.
    pose proof (bytes_at_bound _ _ _ _ SRC) as BS. rewrite zb_length in BS.
    assert (LSB : length (zb bs) = length bs) by apply zb_length.
    assert (RFP : rng RNG RSTDERR 232) by (eapply rng_sub'; [exact RIMG| lia]).
    set (S := bv_unsigned a0) in *.
    assert (EA0 : a0 = Z_to_bv 64 S) by (subst S; symmetry; apply Z_to_bv_bv_unsigned).
    pose proof (rw_cells_bound _ _ _ _ FC) as BF.
    pose proof (munch_refl [(lo, bv_unsigned sp); (RSTDERR, RSTDERR + 232)] m) as MU.
    pose proof (wmono_refl asegs m) as WM.
    rewrite EA0. unfold zlength in *.
    eapply implAM_evt. 2:{ intros ms' H; exact H. } cbv beta.
    destruct WST as [W0|(WB & EB)].
    - (* write mode off: wend = 0 -> __towrite(f) -> reload wend -> the join *)
      subst wend.
      unfold file_cells in FC.
      carve_frame 64%nat ST.
      do 7 step. do 6 step.
      if_cases Hw; zify_cond Hw. 2:{ exfalso. clear - Hw. first [lia | cbv in Hw; lia]. }
      step. step.
      eapply evtF_cut.
      { eapply (towrite_proofA RNG _ (Z_to_bv 64 (bv_unsigned sp + -64))) with (buf := RSTDERR_BUF) (bufsize := 0);
          [ rewrite unsigned_lit by (clear; lia); exact FC | apply land8_of_land40A; exact FL40 | clear; lia | clear; lia
          | clear; lia | exact MI | rewrite unsigned_lit by (clear; lia); exact RFP ]. }
      cbv beta. intros ms1 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & mode' & m1 & -> & MU1 & WM1 & MI1 & FC1).
      rewrite unsigned_lit in MU1, FC1 by (clear; lia).
      rewrite (ret_pc_even (addr! (AddrAU.f___fwritex + 0xbc))) by (cbn; lia).
      transport_after_call asegs m0 m1 MU1 WM1.
      unfold file_cells in FC1.
      step. if_cases Ha; zify_cond Ha. 2:{ exfalso. clear - Ha. first [lia | cbv in Ha; lia]. }
      step. step.
      apply evtF_done.
      eapply implAM_mono. 2:{ intros u st' ms' PO. eapply fwx_se_postA_back; [exact MU | exact WM | exact PO]. }
      eapply (fwx_join_seA RNG) with (mode := mode') (flags := flags) (tail := tail);
        [ unfold file_cells; rewrite ?Z.add_0_r in FC1; exact FC1
        | exact FR | exact SRC | exact BYT | unfold zlength; lia | exact ST | unfold OUT_DEPTH; lia | unfold GLOBALS_TOP; lia
        | exact SPHI | split; [exact GOT | exact GUARD] | exact MI1
        | unfold zlength; exact SEPS1 | unfold zlength; clear - SEPS2; lia
        | exact RSTK | exact RIMG | unfold zlength; exact RSRC | unfold zlength; exact S47 | exact RA0 ].
    - (* write mode on at the zero-size buffer: straight to the join *)
      subst wend e.
      unfold file_cells in FC.
      carve_frame 64%nat ST.
      do 7 step. do 6 step.
      if_cases Hw; zify_cond Hw. 1:{ exfalso. clear - Hw. lia. }
      apply evtF_done.
      eapply implAM_mono. 2:{ intros u st' ms' PO. eapply fwx_se_postA_back; [exact MU | exact WM | exact PO]. }
      eapply (fwx_join_seA RNG) with (mode := mode) (flags := flags) (tail := tail);
        [ unfold file_cells; exact FC
        | exact FR | exact SRC | exact BYT | unfold zlength; lia | exact ST | unfold OUT_DEPTH; lia | unfold GLOBALS_TOP; lia
        | exact SPHI | split; [exact GOT | exact GUARD] | exact MI
        | unfold zlength; exact SEPS1 | unfold zlength; clear - SEPS2; lia
        | exact RSTK | exact RIMG | unfold zlength; exact RSRC | unfold zlength; exact S47 | exact RA0 ].
  Qed.
End FwxSeA.
End CANSEC1.
