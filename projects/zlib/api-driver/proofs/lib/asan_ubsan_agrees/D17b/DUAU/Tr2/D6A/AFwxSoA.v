(*                      (                     ,                   ; api r2         , ASan+UBSan pin         , lps         ):
                               =               r9 (                        , TOOLS         ) of the placed DUA r2 text                            (md5                                 , 0 replay
   lines): module paths D17b.DUA -> D17b.DUAU, AddrA -> AddrAU, DAImg -> DAUImg; REVIEW lines 3: REVIEW-HEX x3, 0xffffffff, 32-bit mask values, kept. The walks are kernel-checked
   against the AU image. The ASan headers follow. *)
(*                         (claim              , phase 2 FWR; RULING     names kept): r2 port of the 11-15        
   D17b/D6A/AFwxSoA.v (replay-free) to D17b/DUA/Tr2/D6A/AFwxSoA.v = relabel_a1 + repath_a1 (10 symbol + offset relabels)
   and, by meaning (                   , code only), the same leftover values as F_fwritex_stdout, by the names r2's texts
   give them: RBstdout's bounds addr! (AddrAU.d_stdout__buf + 8 / + 0x408 / + 0x428) (Stdio_kit), F_STDOUT_WRITE /
   F_STDIO_WRITE (StdioFiles), addr! got_ssp and AddrAU.d___stack_chk_guard (F_syscalls), addr! (AddrAU.f___fwritex + 0xe8)
   (the same jalr offset in both __fwritex). Lib/AddrEval imported for addr!; the other return point's rewrite pattern as
   addr! (AddrAU.f___fwritex + 0xbc). Statements unchanged in meaning. *)
(* reloc14 73344f1c5cd06e0350aa95f84a0dca68 *)
(* mmap-port (A-RT fwrite, the start of (d),           ): musl's __fwritex(s, l, stdout) ([a1115]) on the set-16 dsl ASan
   image, in the footprint form, with stdout's FILE in EITHER state (AsanW/StdioFiles.stdout_file): the first output of
   the program reaches __fwritex with write mode still off, and __fwritex calls __towrite (D6A/ATowriteA) before the
   join at [a1115]. This is DU/F_fwritex_so (the UBSan line's proof of the same) moved onto the footprint kit of
            's uni-s16 tree: the walks from the join are AsanW/F_fwritex_gen's with the prologue dropped, and every
   branch is AsanW/F_fwritex_stdout's (the active-only proof) restarted at the join. The returned value is l. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ATowriteA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac acc_hint ::= lazymatch goal with |- acc_in _ (wa ?e, ?n) => change (wa e) with (Z_to_bv 64 e : word); solve_acc1 end.

Notation mem := (word -> option byte).

Section CANSEC1. Context {rc : runConstT}.

(** ** (J1) no room, from the join: the tail call [f->write(f, s, l)] (F_fwritex_gen.fwx_nofit without the prologue) *)
Lemma fwx_nofit_jA : forall RNG (x1 sp gp tp t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 x19 x20 x21 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (ra s0v s1v s2v s3v s4v s5v : word) (j8 : list byte)
    (F : bvmap 5 word) (fc : bv 32) (m : mem)
    (Fp : Z) (flags : word) (wend wpos wbase wfn bufp bufsize fd : Z) (mode : word) (lbf : Z) (tail : list byte) (S l lo : Z),
  rw_cells asegs m (bv_unsigned sp + -64) [CB 8 j8; C8 s5v; C8 s4v; C8 s3v; C8 s2v; C8 s1v; C8 s0v; C8 ra] ->
  rw_cells asegs m Fp (file_cells flags wend wpos wbase wfn bufp bufsize fd mode lbf tail) ->
  (0 < wend < 2^64) -> (0 <= wpos <= wend) -> (wend - wpos < l < 2^64) -> (0 <= S < 2^64) -> (0 <= wfn < 2^64) -> (wfn mod 2 = 0) ->
  stk asegs m lo (bv_unsigned sp + -64) -> (0 <= lo <= bv_unsigned sp - 64) -> (bv_unsigned sp < 2^63) ->
  mem_inv asegs m ->
  (0 <= Fp) -> (Fp + 232 <= lo \/ bv_unsigned sp <= Fp) ->
  rng RNG lo (bv_unsigned sp - lo) -> rng RNG Fp 232 ->
  evtF asegs RNG (fwx_nofit_post ra sp gp tp s0v s1v s2v s3v s4v s5v s6 s7 s8 s9 s10 s11 F fc Fp S l wfn lo m)
      (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 Fp) (Z_to_bv 64 l) a0 (Z_to_bv 64 wend) a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 S) x19 x20 x21 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAU.f___fwritex + 0x34)) fc None m (seg_rom asegs)).
Proof.
  intros until lo. intros FR FC WEND WPOS L SR WFN WFE ST LO SPHI MI Fp0 SEPF RSTK RFP.
  pose proof (rw_cells_bound _ _ _ _ FC) as BF.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  unfold file_cells in FC.
  do 3 step.
  if_cases Hr; zify_cond Hr. 1:{ exfalso. rewrite land_W64, Z.mod_small in Hr by lia. lia. }
  do 13 step.
  rewrite (ret_pc_even wfn) by (first [lia | exact WFE]).
  release_frame FR ST (bv_unsigned sp).
  unfold fwx_nofit_post. sys_finish.
Qed.

(** ** (J2) room and no line buffering ([lbf < 0]), from the join: append into the buffer (F_fwritex_gen.fwx_fit_plain
    without the prologue) *)
Lemma fwx_fit_plain_jA : forall RNG (x1 sp gp tp t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 x19 x20 x21 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (ra s0v s1v s2v s3v s4v s5v : word) (j8 : list byte)
    (F : bvmap 5 word) (fc : bv 32) (m : mem)
    (Fp : Z) (flags : word) (wend wpos wbase wfn bufp bufsize fd : Z) (mode : word) (lbf : Z) (tail : list byte)
    (cap : nat) (junk src : list byte) (S l lo : Z) (SLO1 SHI1 RLO1 RHI1 SLO2 SHI2 RLO2 RHI2 : Z),
  rw_cells asegs m (bv_unsigned sp + -64) [CB 8 j8; C8 s5v; C8 s4v; C8 s3v; C8 s2v; C8 s1v; C8 s0v; C8 ra] ->
  rw_cells asegs m Fp (file_cells flags wend wpos wbase wfn bufp bufsize fd mode lbf tail) ->
  rw_cells asegs m wpos [CB cap junk] -> Z.of_nat cap = wend - wpos ->
  bytes_at asegs m S src -> Z.of_nat (length src) = l ->
  (0 < wend < 2^64) -> (0 <= wpos) -> (l <= wend - wpos) -> (S < 2^64) ->
  (2^31 <= lbf < 2^32) ->
  stk asegs m lo (bv_unsigned sp + -64) -> (0 <= lo <= bv_unsigned sp - 64) -> (bv_unsigned sp < 2^63) ->
  mem_inv asegs m ->
  (0 <= Fp) -> (Fp + 232 <= lo \/ bv_unsigned sp <= Fp) ->
  (wend <= lo \/ bv_unsigned sp <= wpos) -> (wend <= Fp \/ Fp + 232 <= wpos) ->
  (S + l <= wpos \/ wend <= S) -> (S + l <= lo \/ bv_unsigned sp <= S) -> (S + l <= Fp \/ Fp + 232 <= S) ->
  (KHIGH <= lo) -> (lo <= bv_unsigned sp - 64 - 2240) -> (l <= 2^40) ->
  ashenv m -> ashsafe [(Fp + 40, Fp + 48); (wpos, wpos + l)] -> appW [(Fp + 40, Fp + 48); (wpos, wpos + l)] ->
  shclean m SLO1 SHI1 RLO1 RHI1 -> (SLO1 <= S) -> (S + l <= SHI1) -> (SLO1 < SHI1) ->
  shclean m SLO2 SHI2 RLO2 RHI2 -> (SLO2 <= wpos) -> (wpos + l <= SHI2) -> (SLO2 < SHI2) ->
  rng RNG lo (bv_unsigned sp - lo) -> rng_aimg RNG -> rng RNG Fp 232 -> rng RNG S l -> rng RNG wpos (Z.of_nat cap) ->
  rng RNG (shad RLO1) (shad RHI1 - shad RLO1) -> rng RNG (shad RLO2) (shad RHI2 - shad RLO2) ->
  evtF asegs RNG (fwx_ret_post ra sp gp tp s0v s1v s2v s3v s4v s5v s6 s7 s8 s9 s10 s11 F fc
               Fp flags wend wpos wbase wfn bufp bufsize fd mode lbf tail cap junk src S l l lo m)
      (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 Fp) (Z_to_bv 64 l) a0 (Z_to_bv 64 wend) a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 S) x19 x20 x21 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAU.f___fwritex + 0x34)) fc None m (seg_rom asegs)).
Proof.
  intros until RHI2. intros FR FC DST CAPE SRC LEN WEND W0 FIT SHI LBF ST LO SPHI MI Fp0 SEPF SEPW1 SEPW2 SEPS1 SEPS2 SEPS3
    KH LOI L40 ENV SAFE APW SH1 S11 S12 S13 SH2 S21 S22 S23 RSTK RIMG RFP RS RW RSH1 RSH2.
  pose proof (bytes_at_bound _ _ _ _ SRC) as BS.
  pose proof (rw_cells_bound _ _ _ _ FC) as BF.
  pose proof (munch_refl [(lo, bv_unsigned sp); (Fp + 40, Fp + 48); (wpos, wpos + l)] m) as MU.
  pose proof (wmono_refl asegs m) as WM.
  unfold file_cells in FC.
  do 3 step.
  if_cases Hr; zify_cond Hr. 2:{ exfalso. rewrite land_W64, Z.mod_small in Hr by lia. lia. }
  do 3 step.
  pose proof (sx32_neg (Z_to_bv 64 lbf)) as NEG. rewrite unsigned_lit in NEG by lia. rewrite Z.mod_small in NEG by lia.
  specialize (NEG ltac:(lia)).
  if_cases Hl; zify_cond Hl. 2:{ exfalso. lia. }
  eapply (fwx_tail RNG) with (SLO1 := SLO1) (SHI1 := SHI1) (RLO1 := RLO1) (RHI1 := RHI1) (SLO2 := SLO2) (SHI2 := SHI2) (RLO2 := RLO2) (RHI2 := RHI2);
    first [ exact FR | exact FC | exact DST | exact SRC | exact LEN | exact ST | exact MU | exact WM | exact MI
          | exact KH | exact L40 | exact ENV | exact SAFE | exact APW | exact SH1 | exact SH2 | exact RSTK | exact RIMG | exact RFP | exact RS | exact RW | exact RSH1 | exact RSH2 | lia ].
Qed.

Lemma land64_of_land72A : forall f, Z.land f 72 = 0 -> Z.land f 64 = 0.
Proof.
  intros f H. apply Z.bits_inj'. intros i Hi. rewrite Z.land_spec, Z.bits_0.
  destruct (Z.eq_dec i 6) as [->|NE].
  - pose proof (f_equal (fun z => Z.testbit z 6) H) as T. cbn beta in T. rewrite Z.land_spec, Z.bits_0 in T.
    change (Z.testbit 64 6) with true. change (Z.testbit 72 6) with true in T. exact T.
  - change 64 with (2^6). rewrite Z.pow2_bits_eqb by lia. destruct (Z.eqb_spec 6 i); [lia|]. apply Bool.andb_false_r.
Qed.
Lemma land8_of_land72A : forall f, Z.land f 72 = 0 -> Z.land f 8 = 0.
Proof.
  intros f H. apply Z.bits_inj'. intros i Hi. rewrite Z.land_spec, Z.bits_0.
  destruct (Z.eq_dec i 3) as [->|NE].
  - pose proof (f_equal (fun z => Z.testbit z 3) H) as T. cbn beta in T. rewrite Z.land_spec, Z.bits_0 in T.
    change (Z.testbit 8 3) with true. change (Z.testbit 72 3) with true in T. exact T.
  - change 8 with (2^3). rewrite Z.pow2_bits_eqb by lia. destruct (Z.eqb_spec 3 i); [lia|]. apply Bool.andb_false_r.
Qed.

Section FwxSoA.
  Context {St : Type} (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
  Hypothesis GS : forall s so, get_so (set_so so s) = so.
  Hypothesis SS : forall s so so', set_so so' (set_so so s) = set_so so' s.

  (** what [__fwritex(s, l, stdout)] leaves: returns l; the stack below sp, the FILE and its buffer may have changed;
      the FILE is [stdout_file] of the new abstract state; the source bytes are still there *)
  Definition fwx_so_postA (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (S : Z) (bs : list Z) (lo : Z) (canary : word) (m0 : mem) : unit -> St -> machine_state -> Prop :=
    fun _ st' ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (zlength bs)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom asegs)
      /\ munch [(lo, bv_unsigned sp); (RSTDOUT, RSTDOUT + 232); (RSTDOUT_BUF, RSTDOUT_BUF + 1024)] m0 m'
      /\ wmono asegs m0 m' /\ mem_inv asegs m'
      /\ stk asegs m' lo (bv_unsigned sp)
      /\ stdout_file m' (get_so st')
      /\ ssp_cells m' canary
      /\ bytes_at asegs m' S (zb bs).

  (** (J3) from the join with write mode active in memory for [so1] = [stdout_towrite]'s update of [get_so st]: the
      whole [stdout_fwritex bs] *)
  Lemma fwx_join_soA :
    forall RNG (rs : region) (x1 ra sp gp tp t0 t1 t2 s0 s1 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x19 x20 x21 : word)
           (j8 : list byte) (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : St) (so1 : stdout_st)
           (flags mode : word) (tail bufbytes : list byte) (bs : list Z) (S lo : Z) (canary : word),
      (if so_active (get_so st) then get_so st else mkStdout true [] (so_lbf_nl (get_so st)) (so_first (get_so st))) = so1 ->
      so_active so1 = true ->
      rw_cells asegs m RSTDOUT (file_cells flags (RSTDOUT_BUF + 1024) (RSTDOUT_BUF + zlength (so_buf so1)) RSTDOUT_BUF
                                  (if so_first so1 then F_STDOUT_WRITE else F_STDIO_WRITE) RSTDOUT_BUF 1024 1 mode
                                  (if so_lbf_nl so1 then 10 else 0xffffffff) tail) ->
      Z.land (bv_unsigned flags) 72 = 0 ->
      rw_cells asegs m RSTDOUT_BUF [CB 1024 bufbytes] -> firstn (length (so_buf so1)) bufbytes = to_bytes (so_buf so1) ->
      zlength (so_buf so1) <= 1024 ->
      rw_cells asegs m (bv_unsigned sp + -64) [CB 8 j8; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
      bytes_at asegs m S (zb bs) -> Forall (fun c => 0 <= c < 256) bs -> zlength bs < 2^31 ->
      stk asegs m lo (bv_unsigned sp + -64) -> (lo <= bv_unsigned sp - OUT_DEPTH) -> (GLOBALS_TOP <= lo) ->
      (bv_unsigned sp < 2^47) ->
      ssp_cells m canary -> mem_inv asegs m ->
      (S + zlength bs <= lo \/ bv_unsigned sp <= S) ->
      (S + zlength bs <= RSTDOUT \/ RSTDOUT + 232 <= S) ->
      (S + zlength bs <= RSTDOUT_BUF \/ RSTDOUT_BUF + 1024 <= S) ->
      (KHIGH <= lo) -> ashenv m ->
      rclean m rs -> inreg rs S (zlength bs) -> rclean m RBstdout ->
      rng RNG lo (bv_unsigned sp - lo) -> rng_aimg RNG -> rng RNG S (zlength bs) -> rng RNG RSTDOUT 232 -> rng RNG RSTDOUT_BUF 1024 ->
      rrng RNG rs -> rrng RNG RBstdout ->
      (S + zlength bs <= 2^47) -> (0 <= S < 2^64) ->
      implAM RNG (stdout_fwritex get_so set_so bs) st
            (fwx_so_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc S bs lo canary m)
            (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 RSTDOUT) (Z_to_bv 64 (zlength bs)) a0
                     (Z_to_bv 64 (RSTDOUT_BUF + 1024)) a2 a3 a4 a5 a6 a7 (Z_to_bv 64 S) x19 x20 x21 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                F (Z_to_bv 64 (AddrAU.f___fwritex + 0x34)) fc None m (seg_rom asegs)).
  Proof.
    intros until canary.
    intros ETW ACT FC FL72 BUF BUFP BUFL FR SRC BYT BSL ST LO GLO SPHI SSP MI SEPS1 SEPS2 SEPS3
      KH ENV RS1 IN1 RB1 RSTK RIMG RSRC RFP RBUF RSH1 RSH2 S47 RA0.
    pose proof (rclean_shclean _ _ RS1) as SH1. pose proof (rclean_lt _ _ RS1) as LT1. unfold inreg in IN1. destruct IN1 as [IN1a IN1b].
    pose proof (rclean_shclean _ _ RB1) as SH2. pose proof RBstdout_facts as (ER1 & ER2 & ER3 & ER4).
    rewrite ER1, ER2, ER3, ER4 in SH2. unfold rrng in RSH1, RSH2. rewrite ER3, ER4 in RSH2.
    unfold OUT_DEPTH, GLOBALS_TOP, STDOUT_BUFSIZ in *.
    pose proof SSP as SSP0.
    destruct SSP as [GOT GUARD]. unfold got_ssp, ssp_guard in GOT, GUARD.
    pose proof (bytes_at_bound _ _ _ _ SRC) as BS. rewrite zb_length in BS.
    assert (LSB : length (zb bs) = length bs) by apply zb_length.
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    set (buf := so_buf so1) in *.
    assert (LZ : 0 <= zlength buf) by (unfold zlength; lia).
    assert (LS : 0 <= zlength bs) by (unfold zlength; lia).
    pose proof (rw_cells_bound _ _ _ _ BUF) as BB. cbn [cells_size csize Nat.add] in BB.
    assert (LBB : length bufbytes = 1024%nat) by (destruct BUF as [[WF _] _]; cbn in WF; exact (proj1 WF)).
    assert (LTB : length (to_bytes buf) = length buf) by (unfold to_bytes; apply length_map).
    pose proof (land64_of_land72A _ FL72) as FL64.
    assert (BUFB : bytes_at asegs m RSTDOUT_BUF (to_bytes buf)).
    { eapply CB_prefix_bytes_at; [exact BUF|]. rewrite LTB. exact BUFP. }
    unfold zlength in *. unfold file_cells in FC.
    unfold stdout_fwritex, stdout_towrite.
    apply (implAM_updso get_so set_so). rewrite ETW.
    apply (implAM_rdso get_so). rewrite GS.
    set (st1 := set_so so1 st).
    assert (ESO1 : get_so st1 = so1) by (unfold st1; apply GS).
    change (so_buf so1) with buf. unfold STDOUT_BUFSIZ. cbv beta. unfold zlength.
    (* every exit re-establishes [stdout_file] from the active cells *)
    assert (SOF : forall m' (fl md : word) (tl bb : list byte) (b : list Z) (lnl fst : bool),
              rw_cells asegs m' RSTDOUT (file_cells fl (RSTDOUT_BUF + 1024) (RSTDOUT_BUF + Z.of_nat (length b)) RSTDOUT_BUF
                                         (if fst then F_STDOUT_WRITE else F_STDIO_WRITE) RSTDOUT_BUF 1024 1 md (if lnl then 10 else 0xffffffff) tl) ->
              Z.land (bv_unsigned fl) 72 = 0 ->
              rw_cells asegs m' RSTDOUT_BUF [CB 1024 bb] -> firstn (length b) bb = to_bytes b -> (Z.of_nat (length b) <= 1024) ->
              stdout_file m' (mkStdout true b lnl fst)).
    { intros m' fl md tl bb b lnl fst H1 H2 H3 H4 H5. exists fl, md, tl, bb. cbn [so_active so_buf so_lbf_nl so_first].
      split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [exact H4|]. split; [unfold zlength; exact H5|]. intros X; discriminate X. }
    destruct (1024 - Z.of_nat (length buf) <? Z.of_nat (length bs)) eqn:CMP.
    - (* no room: tail call f->write(f, s, l) *)
      pose proof (proj1 (Z.ltb_lt _ _) CMP) as CMP'.
      eapply implAM_evt.
      { eapply (fwx_nofit_jA RNG) with (lo := lo); [exact FR | exact FC | lia | lia | lia | lia
          | destruct (so_first so1); lia | destruct (so_first so1); reflexivity | exact ST | lia | lia | exact MI | lia | lia
          | exact RSTK | exact RFP]. }
      cbv beta. intros ms1 PO.
      destruct PO as (t0' & t2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m1 & -> & MU1 & WM1 & MI1 & ST1).
      transport_after_call asegs m m1 MU1 WM1.
      replace (Z_to_bv 64 (if so_first so1 then F_STDOUT_WRITE else F_STDIO_WRITE) : word) with (Z_to_bv 64 (wfn_of (get_so st1)) : word)
        by (rewrite ESO1; reflexivity).
      eapply implAM_mono.
      { eapply (stdout_writefn_spec get_so set_so GS SS RNG) with (lo := lo) (S := S) (flags := flags) (mode := mode) (tail := tail) (canary := canary);
          [ rewrite ESO1; exact ACT
          | unfold stdout_cells, wfn_of, lbf_of, file_cells; rewrite ESO1; exact FC
          | exact FL64
          | rewrite ESO1; exact BUFB
          | rewrite ESO1; unfold zlength; exact BUFL
          | rewrite <- zb_to_bytes; exact SRC
          | reflexivity | reflexivity | reflexivity
          | exact ST1 | unfold STDOUT_WRITE_DEPTH; lia | unfold GLOBALS_TOP in *; lia
          | split; [exact GOT | exact GUARD] | exact MI1
          | lia | unfold zlength; lia
          | right; unfold zlength; split; lia
          | solve_rng | exact RSRC | exact RIMG
          | exact SPHI | clear - S47 LSB; unfold zlength in *; lia ]. }
      cbv beta. intros [] st' ms' PO.
      destruct PO as (t0'' & t1'' & t2'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5'' & t6'' & m2 & -> & MU2 & WM2 & MI2 & ST2 & FC2 & SSP2 & ->).
      unfold STDOUT_WRITE_DEPTH in MU2.
      rewrite ESO1 in FC2 |- *.
      pose proof (rw_cells_transport asegs _ m1 m2 _ _ BUF MU2 WM2 ltac:(cbn; lia)) as BUF2.
      pose proof (bytes_at_transport asegs _ m1 m2 _ _ SRC MU2 ltac:(cbn; rewrite LSB; lia)) as SRC2.
      unfold fwx_so_postA. do 15 eexists. split; [reflexivity|].
      split. { apply (munch_trans _ m m1 m2).
               - eapply munch_weaken; [| exact MU1]. unfold sub_fp; cbn [outside]; intros; lia.
               - eapply munch_weaken; [| exact MU2]. unfold sub_fp; cbn [outside]; intros; lia. }
      split; [eapply wmono_trans; [exact WM1 | exact WM2] |]. split; [exact MI2|]. split; [exact ST2|].
      split.
      { (* stdout_file *)
        rewrite GS. unfold so_after. eapply SOF with (bb := bufbytes); [| exact FL72 | exact BUF2 | reflexivity | cbn; lia].
        unfold stdout_cells, wfn_of, lbf_of, so_after in FC2. cbn [so_after so_buf so_first so_lbf_nl zlength length Z.of_nat] in FC2. exact FC2. }
      split; [exact SSP2 | exact SRC2].
    - pose proof (proj1 (Z.ltb_ge _ _) CMP) as CMP'.
      (* split the buffer chunk: [to_bytes buf | rest] *)
      pose proof BUF as BUF0.
      apply (rw_cells_split_CB asegs _ _ [] 1024 bufbytes [] [length buf; 1024 - length buf]%nat) in BUF; [| cbn; lia].
      cbn [mk_CB_cells app] in BUF. rewrite BUFP in BUF.
      apply (proj1 (rw_cells_app asegs _ _ [_] _)) in BUF. destruct BUF as [BUFa BUFb].
      cbn [cells_size csize Nat.add] in BUFb. rewrite Nat.add_0_r in BUFb. rewrite firstn_all2 in BUFb by (rewrite length_skipn; lia).
      (* the common finish of the pure-append exits: the post from fwx_ret_post *)
      assert (APPFIN : forall (m2 : mem) (t0x t1x t2x a1x a2x a3x a4x a5x a6x a7x t3x t4x t5x t6x : word),
        munch [(lo, bv_unsigned sp); (RSTDOUT + 40, RSTDOUT + 48);
               (RSTDOUT_BUF + Z.of_nat (length buf), RSTDOUT_BUF + Z.of_nat (length buf) + Z.of_nat (length bs))] m m2 ->
        wmono asegs m m2 -> mem_inv asegs m2 -> stk asegs m2 lo (bv_unsigned sp) ->
        rw_cells asegs m2 RSTDOUT (file_cells flags (RSTDOUT_BUF + 1024) (RSTDOUT_BUF + Z.of_nat (length buf) + Z.of_nat (length bs)) RSTDOUT_BUF
                                    (if so_first so1 then F_STDOUT_WRITE else F_STDIO_WRITE) RSTDOUT_BUF 1024 1 mode
                                    (if so_lbf_nl so1 then 10 else 0xffffffff) tail) ->
        rw_cells asegs m2 (RSTDOUT_BUF + Z.of_nat (length buf))
          [CB (length (zb bs)) (zb bs); CB (1024 - length buf - length (zb bs))%nat (skipn (length (zb bs)) (skipn (length buf) bufbytes))] ->
        bytes_at asegs m2 S (zb bs) ->
        fwx_so_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc S bs lo canary m tt
          (set_so (mkStdout (so_active so1) (so_buf so1 ++ bs) (so_lbf_nl so1) (so_first so1)) st)
          (MS (mkR ra sp gp tp t0x t1x t2x s0 s1 (Z_to_bv 64 (Z.of_nat (length bs))) a1x a2x a3x a4x a5x a6x a7x
                   s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3x t4x t5x t6x)
              F (ret_pc ra) fc None m2 (seg_rom asegs))).
      { intros m2 t0x t1x t2x a1x a2x a3x a4x a5x a6x a7x t3x t4x t5x t6x MU2 WM2 MI2 ST2 FC2 DST2 SRC2.
        unfold fwx_so_postA. do 15 eexists.
        split. { unfold zlength. reflexivity. }
        split. { eapply munch_weaken; [| exact MU2]. unfold sub_fp; cbn [outside]; intros; lia. }
        split; [exact WM2|]. split; [exact MI2|]. split; [exact ST2|].
        assert (GOT2 : rw_cells asegs m2 (addr! got_ssp) [C8 (Z_to_bv 64 AddrAU.d___stack_chk_guard)]).
        { eapply (rw_cells_transport asegs _ m m2); [exact GOT | exact MU2 | exact WM2 | cbn; lia]. }
        assert (GUARD2 : rw_cells asegs m2 AddrAU.d___stack_chk_guard [C8 canary]).
        { eapply (rw_cells_transport asegs _ m m2); [exact GUARD | exact MU2 | exact WM2 | cbn; lia]. }
        assert (BUFa2 : rw_cells asegs m2 RSTDOUT_BUF [CB (length buf) (to_bytes buf)]).
        { eapply (rw_cells_transport asegs _ m m2); [exact BUFa | exact MU2 | exact WM2 | cbn; lia]. }
        split.
        { (* stdout_file *)
          rewrite GS. cbn [so_active so_buf so_lbf_nl so_first].
          assert (J : rw_cells asegs m2 RSTDOUT_BUF ([] ++ [CB (length buf) (to_bytes buf); CB (length (zb bs)) (zb bs); CB (1024 - length buf - length (zb bs))%nat (skipn (length (zb bs)) (skipn (length buf) bufbytes))] ++ [])).
          { cbn [app]. apply (proj2 (rw_cells_app asegs _ _ [_] _)); split; [exact BUFa2|].
            cbn [cells_size csize]. rewrite Nat.add_0_r. exact DST2. }
          apply rw_cells_merge in J. cbn [cells_size cells_bytes csize cbytes app Nat.add] in J. rewrite app_nil_r in J.
          rewrite LSB in J.
          replace (length buf + (length bs + (1024 - length buf - length bs + 0)))%nat with 1024%nat in J by lia.
          rewrite ACT. eapply SOF; [| exact FL72 | exact J | | change (so_buf so1) with buf; rewrite length_app; clear - CMP'; lia].
          - unfold file_cells. change (so_buf so1) with buf. rewrite length_app, Nat2Z.inj_add, Z.add_assoc. exact FC2.
          - change (so_buf so1) with buf. rewrite length_app, app_assoc, firstn_app, length_app, LTB, LSB, Nat.sub_diag, firstn_O, app_nil_r.
            rewrite firstn_all2 by (rewrite length_app, LTB, LSB; lia). unfold to_bytes, zb. rewrite map_app. reflexivity. }
        split; [split; [exact GOT2 | exact GUARD2] | exact SRC2]. }
      destruct (so_lbf_nl so1) eqn:LBF.
      2: { (* lbf = -1: plain append *)
        apply implAM_upd. cbv beta. rewrite ESO1. unfold st1. rewrite SS.
        eapply evtF_mono.
        { eapply (fwx_fit_plain_jA RNG) with (lo := lo) (cap := (1024 - length buf)%nat) (src := zb bs) (S := S)
            (Fp := RSTDOUT) (wend := RSTDOUT_BUF + 1024) (wpos := RSTDOUT_BUF + Z.of_nat (length buf)) (junk := skipn (length buf) bufbytes)
            (SLO1 := r_lo rs) (SHI1 := r_hi rs) (RLO1 := r_rlo rs) (RHI1 := r_rhi rs) (SLO2 := (addr! (AddrAU.d_stdout__buf + 8))) (SHI2 := (addr! (AddrAU.d_stdout__buf + 0x408))) (RLO2 := AddrAU.d_ofl_lock) (RHI2 := (addr! (AddrAU.d_stdout__buf + 0x428)));
            [ exact FR | exact FC | exact BUFb | lia | exact SRC | rewrite LSB; reflexivity | try lia .. ];
            first [ exact ST | exact MI | exact KH | exact ENV | exact SH1 | exact SH2 | exact RSTK | exact RIMG | exact RSRC | exact RFP | exact RBUF | exact RSH1 | exact RSH2
                  | apply ashsafe_stdout; lia | apply appW_stdout; lia | solve_rng | lia ]. }
        cbv beta. intros ms' PO.
        destruct PO as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m2 & -> & MU2 & WM2 & MI2 & ST2 & FC2 & DST2 & SRC2).
        rewrite ?LBF. apply APPFIN; assumption. }
      pose proof (after_last_nl_range bs) as IR. unfold zlength in IR.
      (* the two pure-append exits through [fwx_tail] (i = 0) end the same way *)
      assert (TAILFIN : forall (x1' t0x t1x t2x a1x a2x a3x a4x a5x a6x a7x t3x t4x t5x t6x x20' x21' : word),
        evtF asegs RNG (fun ms' => fwx_so_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc S bs lo canary m tt
                                 (set_so (mkStdout (so_active so1) (so_buf so1 ++ bs) (so_lbf_nl so1) (so_first so1)) st) ms')
            (MS (mkR x1' (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0x t1x t2x (Z_to_bv 64 RSTDOUT) (Z_to_bv 64 (Z.of_nat (length bs)))
                     (Z_to_bv 64 (RSTDOUT_BUF + Z.of_nat (length buf))) a1x a2x a3x a4x a5x a6x a7x (Z_to_bv 64 S) (Z_to_bv 64 0) x20' x21' s6 s7 s8 s9 s10 s11 t3x t4x t5x t6x)
                F (Z_to_bv 64 (AddrAU.f___fwritex + 0xf8)) fc None m (seg_rom asegs))).
      { intros.
        pose proof (munch_refl [(lo, bv_unsigned sp); (RSTDOUT + 40, RSTDOUT + 48); (RSTDOUT_BUF + Z.of_nat (length buf), RSTDOUT_BUF + Z.of_nat (length buf) + Z.of_nat (length bs))] m) as MU.
        pose proof (wmono_refl asegs m) as WM.
        eapply evtF_mono.
        { eapply (fwx_tail RNG) with (lo := lo) (cap := (1024 - length buf)%nat) (src := zb bs) (i := 0) (m0 := m)
            (SLO1 := r_lo rs) (SHI1 := r_hi rs) (RLO1 := r_rlo rs) (RHI1 := r_rhi rs) (SLO2 := (addr! (AddrAU.d_stdout__buf + 8))) (SHI2 := (addr! (AddrAU.d_stdout__buf + 0x408))) (RLO2 := AddrAU.d_ofl_lock) (RHI2 := (addr! (AddrAU.d_stdout__buf + 0x428)));
            [ exact FR | exact FC | exact BUFb | clear - LSB CMP'; lia | exact SRC | rewrite LSB; reflexivity | exact ST
            | clear - LO GLO; lia | clear - SPHI; lia | exact MU | exact WM | exact MI
            | try (cbn in RA0; clear - RA0 LSB CMP' BUFL LZ LS SEPS1 SEPS2 SEPS3 BS GLO LO SPHI KH IN1a IN1b LT1; lia) .. ];
          first [ exact ST | exact MI | exact KH | exact ENV | exact SH1 | exact SH2 | exact RSTK | exact RIMG | exact RSRC | exact RFP | exact RBUF | exact RSH1 | exact RSH2
                | apply ashsafe_stdout; lia | apply appW_stdout; lia | solve_rng | lia ]. }
        cbv beta. intros ms' PO.
        destruct PO as (t0' & t1' & t2' & a1' & a2' & a3'' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m2 & -> & MU2 & WM2 & MI2 & ST2 & FC2 & DST2 & SRC2).
        change (0 + Z.of_nat (length bs)) with (Z.of_nat (length bs)).
        rewrite ?LBF. apply APPFIN; assumption. }
      destruct (0 <? after_last_nl bs) eqn:CI.
      2: { (* no newline in s (or s empty): pure append through the scan *)
        pose proof (proj1 (Z.ltb_ge _ _) CI) as CI'.
        apply implAM_retb. apply implAM_upd. cbv beta. rewrite ESO1. unfold st1. rewrite SS.
        replace (after_last_nl bs) with 0 by (clear - CI' IR; lia). change (skipn (Z.to_nat 0) bs) with bs.
        do 3 step.
        if_cases Hr; zify_cond Hr. 2:{ exfalso. rewrite land_W64, Z.mod_small in Hr by lia. clear - Hr CMP'. lia. }
        do 3 step.
        if_cases Hl; zify_cond Hl.
        1:{ exfalso. clear - Hl. replace (bv_unsigned (sx32 (Z_to_bv 64 10))) with 10 in Hl by reflexivity. lia. }
        step. if_cases Hz; zify_cond Hz.
        1:{ (* l = 0: straight to the tail *) apply TAILFIN. }
        (* l > 0: the scan runs to the end *)
        do 4 step.
        replace (Z_to_bv 64 (-1) : word) with (Z_to_bv 64 (-1 - 0) : word) by reflexivity.
        eapply (scan_loop RNG _ sp) with (bs := bs) (n := length bs);
          [ exact SRC | reflexivity | exact BYT | clear - Hz LS; lia | clear - BSL; lia | first [exact RSRC | unfold zlength in *; exact RSRC | solve_rng] | | | clear - Hz; lia | clear - Hz LS; lia | ].
        3:{ rewrite Z.sub_0_r, Nat2Z.id, skipn_all. intros H; exact H. }
        2:{ intros k a3x Hk Hanl. exfalso. clear - Hk Hanl CI'. lia. }
        cbv beta. intros a3x _.
        step. step. apply TAILFIN. }
      (* a newline in s: the scan finds it, f->write(f, s, i) flushes, the tail buffers the rest *)
      pose proof (proj1 (Z.ltb_lt _ _) CI) as CI'.
      set (i := after_last_nl bs) in *.
      assert (ESP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -64)) = bv_unsigned sp + -64) by (apply unsigned_lit; clear - RSP LO GLO; lia).
      eapply implAM_evt with (P := fun ms1 => exists (k : Z) (a3x : word),
          0 <= k < Z.of_nat (length bs) /\ i = Z.of_nat (length bs) - k /\
          ms1 = MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 RSTDOUT) (Z_to_bv 64 (Z.of_nat (length bs))) (Z_to_bv 64 (RSTDOUT_BUF + Z.of_nat (length buf)))
                  (Z_to_bv 64 (-1 - k)) (Z_to_bv 64 10) a3x a4 a5 a6 a7 (Z_to_bv 64 S) (Z_to_bv 64 0) (Z_to_bv 64 k) (Z_to_bv 64 (S + Z.of_nat (length bs)))
                  s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (AddrAU.f___fwritex + 0xd0)) fc None m (seg_rom asegs)).
      { do 3 step.
        if_cases Hr; zify_cond Hr. 2:{ exfalso. rewrite land_W64, Z.mod_small in Hr by lia. clear - Hr CMP'. lia. }
        do 3 step.
        if_cases Hl; zify_cond Hl.
        1:{ exfalso. clear - Hl. replace (bv_unsigned (sx32 (Z_to_bv 64 10))) with 10 in Hl by reflexivity. lia. }
        step. if_cases Hz; zify_cond Hz.
        1:{ exfalso. clear - Hz CI' IR. lia. }
        do 4 step.
        replace (Z_to_bv 64 (-1) : word) with (Z_to_bv 64 (-1 - 0) : word) by reflexivity.
        eapply (scan_loop RNG _ sp) with (bs := bs) (n := length bs);
          [ exact SRC | reflexivity | exact BYT | clear - Hz LS; lia | clear - BSL; lia | first [exact RSRC | unfold zlength in *; exact RSRC | solve_rng] | | | clear - Hz; lia | clear - Hz LS; lia | ].
        3:{ rewrite Z.sub_0_r, Nat2Z.id, skipn_all. intros H; exact H. }
        1:{ intros a3x Hanl. exfalso. clear - Hanl CI'. subst i. lia. }
        cbv beta. intros k a3x Hk Hanl.
        apply evtF_done. exists k, a3x.
        split; [exact Hk|]. split; [subst i; exact Hanl|]. reflexivity. }
      intros ms1 (k & a3x & Hk & Hik & ->).
      eapply implAM_evt. 2:{ intros ms' H; exact H. } cbv beta.
      do 5 step. step.
      rewrite ?zbv_sub_wrap. rewrite ?(unsigned_lit k) by (clear - Hk BSL; lia).
      try rewrite (Z.add_opp_r (Z.of_nat (length bs)) k).
      assert (LFI : zlength (firstn (Z.to_nat i) bs) = Z.of_nat (length bs) - k).
      { unfold zlength. rewrite length_firstn. clear - Hk Hik IR. lia. }
      rewrite <- LFI.
      rewrite (ret_pc_even _) by (destruct (so_first so1); cbn; lia).
      replace (Z_to_bv 64 (if so_first so1 then F_STDOUT_WRITE else F_STDIO_WRITE) : word) with (Z_to_bv 64 (wfn_of (get_so st1)) : word)
        by (rewrite ESO1; reflexivity).
      assert (SRCa : bytes_at asegs m S (to_bytes (firstn (Z.to_nat i) bs))).
      { rewrite <- (firstn_skipn (Z.to_nat i) bs), zb_app in SRC. exact (proj1 (proj1 (bytes_at_app _ _ _ _ _) SRC)). }
      apply evtF_done.
      eapply implAM_bind.
      { eapply (stdout_writefn_spec get_so set_so GS SS RNG) with (lo := lo) (S := S) (flags := flags) (mode := mode) (tail := tail) (canary := canary);
          [ rewrite ESO1; exact ACT
          | unfold stdout_cells, wfn_of, lbf_of, file_cells; rewrite ESO1, LBF; exact FC
          | exact FL64
          | rewrite ESO1; exact BUFB
          | rewrite ESO1; unfold zlength; exact BUFL
          | exact SRCa
          | reflexivity | reflexivity | reflexivity
          | rewrite ESP; exact ST | rewrite ESP; unfold STDOUT_WRITE_DEPTH; clear - LO; lia | unfold GLOBALS_TOP in *; exact GLO
          | split; [exact GOT | exact GUARD] | exact MI
          | cbn in RA0; clear - RA0; lia | clear - LFI BS Hk; lia
          | right; rewrite ESP; clear - LFI Hk SEPS1 SEPS2; split; lia
          | rewrite ESP; solve_rng
          | eapply rng_sub; [exact RSRC| clear - BS; lia| rewrite ?LFI; unfold zlength; rewrite ?length_firstn; clear - Hk Hik IR BS; lia]
          | exact RIMG
          | rewrite ESP; clear - SPHI RSP; lia | clear - LFI BS Hk S47; unfold zlength in *; lia ]. }
      cbv beta. intros [] st2 ms2 PO2.
      destruct PO2 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m2 & -> & MU2 & WM2 & MI2 & ST2 & FC2 & SSP2 & ->).
      unfold STDOUT_WRITE_DEPTH in MU2.
      rewrite ESP in MU2, ST2. rewrite ESO1 in FC2 |- *.
      apply implAM_upd. cbv beta. rewrite GS. unfold st1. rewrite !SS. cbn [so_active so_buf so_lbf_nl so_first so_after].
      assert (FR2 : rw_cells asegs m2 (bv_unsigned sp + -64) [CB 8 j8; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
      { eapply (rw_cells_transport asegs _ m m2); [exact FR | exact MU2 | exact WM2 | cbn; clear - LO GLO RSP; lia]. }
      assert (BUF2 : rw_cells asegs m2 RSTDOUT_BUF [CB 1024 bufbytes]).
      { eapply (rw_cells_transport asegs _ m m2); [exact BUF0 | exact MU2 | exact WM2 | cbn; clear - GLO LO; lia]. }
      assert (SRC2 : bytes_at asegs m2 S (zb bs)).
      { eapply (bytes_at_transport asegs _ m m2); [exact SRC | exact MU2 | cbn; rewrite LSB; clear - SEPS1 SEPS2 GLO LO; lia]. }
      clear SRCa BUFa BUFb BUFB FC.
      unfold stdout_cells, file_cells, wfn_of, lbf_of in FC2. cbn [so_active so_buf so_lbf_nl so_first so_after zlength length Z.of_nat] in FC2.
      rewrite Z.add_0_r, LBF in FC2.
      rewrite (ret_pc_even (addr! (AddrAU.f___fwritex + 0xe8))) by (cbn; lia).
      step. if_cases Hn; zify_cond Hn. 1:{ exfalso. clear - Hn. lia. }
      step. step. step.
      rewrite ?zbv_sub_wrap. rewrite ?(unsigned_lit k) by (clear - Hk BSL; lia).
      try rewrite (Z.add_opp_r (S + Z.of_nat (length bs)) k).
      set (S2 := (S + Z.of_nat (length bs) - k) mod 2^64).
      replace (Z_to_bv 64 (S + Z.of_nat (length bs) - k) : word) with (Z_to_bv 64 S2 : word) by (subst S2; apply ZBridge.Z_to_bv_mod64).
      assert (HS2 : 0 <= S2 < 2^64) by (subst S2; apply Z.mod_pos_bound; reflexivity).
      assert (HS2c : S2 = S + Z.of_nat (length bs) - k \/ (S2 = 0 /\ k = 0 /\ S + Z.of_nat (length bs) = 2^64)).
      { subst S2. cbn in RA0. destruct (Z.eq_dec (S + Z.of_nat (length bs) - k) (2^64)) as [E|E].
        - right. rewrite E. rewrite Z_mod_same_full. clear - E Hk BS RA0. lia.
        - left. rewrite Z.mod_small; [clear; lia|]. clear - BS Hk E RA0. lia. }
      assert (SRCk : bytes_at asegs m2 S2 (zb (skipn (Z.to_nat i) bs))).
      { destruct (Z.eq_dec k 0) as [K0|K0].
        - replace (skipn (Z.to_nat i) bs) with (@nil Z) by (symmetry; apply skipn_all2; clear - Hik K0 IR; lia).
          apply bytes_at_nil. clear - HS2; lia.
        - destruct HS2c as [E|[_ [E _]]]; [| exfalso; exact (K0 E)]. rewrite E.
          pose proof SRC2 as X. rewrite <- (firstn_skipn (Z.to_nat i) bs), zb_app in X.
          apply (proj1 (bytes_at_app _ _ _ _ _)) in X. destruct X as [_ X]. rewrite zb_length, length_firstn in X.
          replace (S + Z.of_nat (length bs) - k) with (S + Z.of_nat (Nat.min (Z.to_nat i) (length bs))) by (clear - Hik Hk IR; lia). exact X. }
      assert (HS2e : S2 = S + Z.of_nat (length bs) - k).
      { destruct HS2c as [E|(_ & _ & E)]; [exact E|]. exfalso.
        pose proof (shclean_app_blk _ _ _ _ _ SH1) as AB. unfold app_blk, KLOW, KHIGH, KEND in AB. clear - AB E IN1a IN1b. lia. }
      xport_env ENV MU2 WM2 as ENV2.
      xport_reg RS1 MU2 WM2 as RS1b. pose proof (rclean_shclean _ _ RS1b) as SH1b.
      xport_reg RB1 MU2 WM2 as RB1b. pose proof (rclean_shclean _ _ RB1b) as SH2b. rewrite ER1, ER2, ER3, ER4 in SH2b.
      eapply evtF_mono.
      { eapply (fwx_tail RNG) with (lo := lo) (cap := 1024%nat) (src := zb (skipn (Z.to_nat i) bs)) (m0 := m2) (S := S2)
          (SLO1 := r_lo rs) (SHI1 := r_hi rs) (RLO1 := r_rlo rs) (RHI1 := r_rhi rs) (SLO2 := (addr! (AddrAU.d_stdout__buf + 8))) (SHI2 := (addr! (AddrAU.d_stdout__buf + 0x408))) (RLO2 := AddrAU.d_ofl_lock) (RHI2 := (addr! (AddrAU.d_stdout__buf + 0x428)));
          [ exact FR2 | exact FC2 | exact BUF2
          | rewrite zb_length, length_skipn; clear - CMP' LZ; lia
          | exact SRCk
          | rewrite zb_length, length_skipn; clear - Hik Hk IR; lia
          | exact ST2
          | clear - LO GLO; lia | clear - SPHI; lia | apply munch_refl | apply wmono_refl | exact MI2
          | try (cbn in RA0; clear - RA0 HS2 HS2c LFI Hik Hk IR LSB CMP' BUFL LZ LS SEPS1 SEPS2 SEPS3 BS GLO LO SPHI KH IN1a IN1b LT1; lia) .. ];
          first [ exact ST2 | exact MI2 | exact KH | exact ENV2 | exact SH1b | exact SH2b | exact RSTK | exact RIMG | exact RFP | exact RBUF | exact RSH1 | exact RSH2
                | apply ashsafe_stdout; lia | apply appW_stdout; lia
                | rewrite HS2e; solve_rng | solve_rng | rewrite HS2e; clear - IN1a IN1b Hk Hik IR BS LT1; lia | lia ]. }
      cbv beta. intros ms' PO.
      destruct PO as (t0'' & t1'' & t2'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5'' & t6'' & m3 & -> & MU3 & WM3 & MI3 & ST3 & FC3 & DST3 & SRC3).
      unfold fwx_so_postA. do 15 eexists.
      split. { rewrite LFI. unfold zlength. replace (Z.of_nat (length bs) - k + k) with (Z.of_nat (length bs)) by (clear; lia). reflexivity. }
      split. { apply (munch_trans _ m m2 m3).
               - eapply munch_weaken; [| exact MU2]. unfold sub_fp; cbn [outside]; intros; lia.
               - eapply munch_weaken; [| exact MU3]. unfold sub_fp; cbn [outside]; intros; lia. }
      split. { eapply wmono_trans; [exact WM2 | exact WM3]. }
      split; [exact MI3|]. split; [exact ST3|].
      assert (SRC3f : bytes_at asegs m3 S (zb bs)).
      { eapply (bytes_at_transport asegs _ m2 m3); [exact SRC2 | exact MU3 | cbn; rewrite LSB; clear - SEPS1 SEPS2 SEPS3 GLO LO Hk CMP'; lia]. }
      destruct SSP2 as [GOT2 GUARD2]. unfold got_ssp, ssp_guard in GOT2, GUARD2.
      assert (GOT3 : rw_cells asegs m3 (addr! got_ssp) [C8 (Z_to_bv 64 AddrAU.d___stack_chk_guard)]).
      { eapply (rw_cells_transport asegs _ m2 m3); [exact GOT2 | exact MU3 | exact WM3 | cbn; clear - GLO LO Hk; lia]. }
      assert (GUARD3 : rw_cells asegs m3 AddrAU.d___stack_chk_guard [C8 canary]).
      { eapply (rw_cells_transport asegs _ m2 m3); [exact GUARD2 | exact MU3 | exact WM3 | cbn; clear - GLO LO Hk; lia]. }
      split.
      { rewrite GS. cbn [so_active so_buf so_lbf_nl so_first app].
        eapply SOF with (bb := zb (skipn (Z.to_nat i) bs) ++ skipn (length (zb (skipn (Z.to_nat i) bs))) bufbytes); [| exact FL72 | | | ].
        - unfold file_cells. rewrite length_skipn.
          replace (RSTDOUT_BUF + Z.of_nat (length bs - Z.to_nat i)) with (RSTDOUT_BUF + k) by (clear - Hik Hk IR; lia). rewrite ?LBF. exact FC3.
        - assert (J : rw_cells asegs m3 RSTDOUT_BUF ([] ++ [CB (length (zb (skipn (Z.to_nat i) bs))) (zb (skipn (Z.to_nat i) bs)); CB (1024 - length (zb (skipn (Z.to_nat i) bs)))%nat (skipn (length (zb (skipn (Z.to_nat i) bs))) bufbytes)] ++ [])) by exact DST3.
          apply rw_cells_merge in J. cbn [cells_size cells_bytes csize cbytes app Nat.add] in J. rewrite app_nil_r in J.
          replace (length (zb (skipn (Z.to_nat i) bs)) + (1024 - length (zb (skipn (Z.to_nat i) bs)) + 0))%nat with 1024%nat in J
            by (rewrite zb_length, length_skipn; clear - Hik Hk IR CMP' LZ; lia).
          exact J.
        - rewrite <- (zb_length (skipn (Z.to_nat i) bs)), firstn_app, Nat.sub_diag, firstn_O, app_nil_r, firstn_all. reflexivity.
        - rewrite length_skipn. clear - CMP' LZ Hik IR Hk; lia. }
      split; [split; [exact GOT3 | exact GUARD3] | exact SRC3f].
  Qed.

  (** the post of [fwx_join_soA] moved back to an earlier memory [m] through the caller's footprint *)
  Lemma fwx_so_postA_back : forall ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc S bs lo canary (m mj : mem) u st' ms',
    munch [(lo, bv_unsigned sp); (RSTDOUT, RSTDOUT + 232); (RSTDOUT_BUF, RSTDOUT_BUF + 1024)] m mj -> wmono asegs m mj ->
    fwx_so_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc S bs lo canary mj u st' ms' ->
    fwx_so_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc S bs lo canary m u st' ms'.
  Proof.
    intros until ms'. intros MU WM PO.
    destruct PO as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & E & MU' & WM' & REST).
    exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m'.
    split; [exact E|]. split; [eapply munch_trans; [exact MU | exact MU']|]. split; [eapply wmono_trans; [exact WM | exact WM']|]. exact REST.
  Qed.

  (** ** [__fwritex(s, l, stdout)] from its ENTRY, the FILE in either state: [__towrite] first when write mode is off *)
  Theorem fwritex_soA :
    forall RNG (rs : region) (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : St) (bs : list Z) (lo : Z) (canary : word),
      stdout_file m (get_so st) ->
      bytes_at asegs m (bv_unsigned a0) (zb bs) -> Forall (fun c => 0 <= c < 256) bs -> zlength bs < 2^31 ->
      a1 = Z_to_bv 64 (zlength bs) -> a2 = Z_to_bv 64 RSTDOUT ->
      stk asegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - OUT_DEPTH) -> (GLOBALS_TOP <= lo) ->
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
            (fwx_so_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (bv_unsigned a0) bs lo canary m)
            (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                F (Z_to_bv 64 AddrAU.f___fwritex) fc None m (seg_rom asegs)).
  Proof.
    intros until canary. intros SOF0 SRC BYT BSL -> -> ST LO GLO SPHI SSP MI SEPS1 SEPS2 SEPS3
      KH ENV RS1 IN1 RB1 RSTK RIMG RSRC RFP RBUF RSH1 RSH2 S47.
    destruct SOF0 as (flags & mode & tail & bufbytes & FC & FL72 & BUF & BUFP & BUFL & INACT).
    unfold OUT_DEPTH, GLOBALS_TOP in *.
    destruct SSP as [GOT GUARD]. unfold got_ssp, ssp_guard in GOT, GUARD.
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    pose proof (bv_unsigned_in_range 64 a0) as RA0. unfold bv_modulus in RA0. cbn in RA0.
    pose proof (bytes_at_bound _ _ _ _ SRC) as BS. rewrite zb_length in BS.
    assert (LSB : length (zb bs) = length bs) by apply zb_length.
    set (S := bv_unsigned a0) in *.
    assert (EA0 : a0 = Z_to_bv 64 S) by (subst S; symmetry; apply Z_to_bv_bv_unsigned).
    pose proof (rw_cells_bound _ _ _ _ FC) as BF.
    pose proof (munch_refl [(lo, bv_unsigned sp); (RSTDOUT, RSTDOUT + 232); (RSTDOUT_BUF, RSTDOUT_BUF + 1024)] m) as MU.
    pose proof (wmono_refl asegs m) as WM.
    rewrite EA0. unfold zlength in *.
    eapply implAM_evt. 2:{ intros ms' H; exact H. } cbv beta.
    destruct (so_active (get_so st)) eqn:ACT.
    - (* write mode active: straight to the join *)
      unfold file_cells in FC.
      carve_frame 64%nat ST.
      step. step. step. step. step. step. step. step. step. step. step. step. step.
      if_cases Hw; zify_cond Hw. 1:{ exfalso. clear - Hw. lia. }
      apply evtF_done.
      xport_env ENV MU WM as ENVj. xport_reg RS1 MU WM as RS1j. xport_reg RB1 MU WM as RB1j.
      eapply implAM_mono. 2:{ intros u st' ms' PO. eapply fwx_so_postA_back; [exact MU | exact WM | exact PO]. }
      eapply (fwx_join_soA RNG rs) with (so1 := get_so st) (bufbytes := bufbytes);
        [ rewrite ACT; reflexivity | exact ACT | unfold file_cells; exact FC | exact FL72 | exact BUF | exact BUFP | exact BUFL
        | exact FR | exact SRC | exact BYT | exact BSL | exact ST | exact LO | exact GLO | exact SPHI | split; [exact GOT | exact GUARD] | exact MI
        | exact SEPS1 | exact SEPS2 | exact SEPS3 | exact KH | exact ENVj | exact RS1j | exact IN1 | exact RB1j
        | exact RSTK | exact RIMG | exact RSRC | exact RFP | exact RBUF | exact RSH1 | exact RSH2 | exact S47 | exact RA0 ].
    - (* not yet in write mode: wend = 0 -> __towrite(f) -> reload wend -> the join *)
      specialize (INACT eq_refl).
      unfold file_cells in FC.
      carve_frame 64%nat ST.
      step. step. step. step. step. step. step. step. step. step. step. step. step.
      if_cases Hw; zify_cond Hw. 2:{ exfalso. clear - Hw. first [lia | cbv in Hw; lia]. }
      step. step.
      eapply evtF_cut.
      { eapply (towrite_proofA RNG _ (Z_to_bv 64 (bv_unsigned sp + -64))) with (buf := RSTDOUT_BUF) (bufsize := 1024);
          [ rewrite unsigned_lit by (clear; lia); exact FC | apply land8_of_land72A; exact FL72 | clear; lia | clear; lia | clear; lia | exact MI
          | rewrite unsigned_lit by (clear; lia); exact RFP ]. }
      cbv beta. intros ms1 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & mode' & m1 & -> & MU1 & WM1 & MI1 & FC1).
      rewrite unsigned_lit in MU1, FC1 by (clear; lia).
      rewrite (ret_pc_even (addr! (AddrAU.f___fwritex + 0xbc))) by (cbn; lia).
      transport_after_call asegs m0 m1 MU1 WM1.
      unfold file_cells in FC1.
      step. if_cases Ha; zify_cond Ha. 2:{ exfalso. clear - Ha. first [lia | cbv in Ha; lia]. }
      step. step.
      apply evtF_done.
      xport_env ENV MU WM as ENVj. xport_reg RS1 MU WM as RS1j. xport_reg RB1 MU WM as RB1j.
      eapply implAM_mono. 2:{ intros u st' ms' PO. eapply fwx_so_postA_back; [exact MU | exact WM | exact PO]. }
      eapply (fwx_join_soA RNG rs) with (so1 := mkStdout true [] (so_lbf_nl (get_so st)) (so_first (get_so st))) (bufbytes := bufbytes) (mode := mode') (flags := flags) (tail := tail);
        [ rewrite ACT; reflexivity | reflexivity | | exact FL72 | exact BUF | reflexivity | clear; unfold zlength; cbn; lia
        | exact FR | exact SRC | exact BYT | exact BSL | exact ST | exact LO | exact GLO | exact SPHI | split; [exact GOT | exact GUARD] | exact MI1
        | exact SEPS1 | exact SEPS2 | exact SEPS3 | exact KH | exact ENVj | exact RS1j | exact IN1 | exact RB1j
        | exact RSTK | exact RIMG | exact RSRC | exact RFP | exact RBUF | exact RSH1 | exact RSH2 | exact S47 | exact RA0 ].
      cbn [so_buf so_first so_lbf_nl]. unfold zlength, file_cells. cbn [length Z.of_nat]. rewrite Z.add_0_r. exact FC1.
  Qed.

End FwxSoA.
End CANSEC1.
