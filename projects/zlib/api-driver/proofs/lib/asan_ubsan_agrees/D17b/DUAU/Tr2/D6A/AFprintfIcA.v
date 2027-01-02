(*            (shared C5               , rules               ):                               ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* RETARGET (         ,           ,                 ):                (         ) with the AddrA qualifier wrote no change;
       (          , decimal image literals): line 176 `assert (GLO :         <= lo)` -> `assert (GLO : AddrAU.img_hi <= lo)`; line 200 `inreg rpfx       9` -> `inreg rpfx AddrAU.a_printf_core_3 9` (by the       names the callee AsanW/F_printf_core and AsanW/StdioFiles use: AddrAU.a_printf_core_3 = CalleeSnp6a.A6A_PFX, GLOBALS_TOP := AddrAU.img_hi; img_lo the same value). Proof port fix (              's I_vfprintf_snA): the check_printf flag cell's base restated in addr! form before recell CKP. Lib/AddrEval imported for addr!. Relabel otherwise: the statements are the 11-15 ones with r2 values. *)
(* reloc14 4885235691ae9d7472b4c714e973558d *)
(*         (B7 AFPR,           , DEV): D6A/AFprintfStmtA.fprintf_run_seA_stmt proved, given printf_common's contract
   with HighMem strings (D6A/PcgHStmtA.pcg_stmtH, a section hypothesis;        's I_pcgWalkH proves it). The model:
   stderr_fprintf's buffering is the pieces through OUT_stderr and the flush (D6A/APrintfOutsA.stderr_bridgeA), which is
   printf_model's run (printf_model_outsA). The walk: the trampoline's j; ___interceptor_fprintf (AddrAU.f____interceptor_fprintf): its frame of
   112 with a2..a7 spilled at sp+64 (the va area), TryAsanInitFromRtl twice (AsanW/F_tryinit), common_flags()->
   check_printf, printf_common(ctx, fmt, ap) (pcg_stmtH), REAL(vfprintf) = musl's vfprintf on stderr
   (D6A/AVfprintfSeA.vfprintf_seA_proof) by jalr, the epilogue. The interceptor walks of AsanW/I_vfprintf_snA and
   D6A/CalleeSnp6aP (snprintf's va spill) are the templates. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Arr SysStep Image FP ITree Nodes Decode.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Bytes PropExec Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import SFW1_lemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import Shadow ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import Stdio_kit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import Stdio_kit2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import Stdio_kitI. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_syscalls. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import StdioFiles. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import MonadF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import RtCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_pop_arg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_printf_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_pop_argL. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_printf_iface3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_snfileA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_sn_writeA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_tryinit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import I_printf_lib. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import I_printf_commonG.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import AVfprintfSeA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import APrintfOutsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import PcgHStmtA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import AFprintfStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeSnp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeSnp6aP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Open Scope Z_scope.

Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac if_litF := lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => let v := eval vm_compute in c in change c with v; cbv iota end.

Section CANSEC1. Context {rc : runConstT}.

(** windows below a bound miss what lies above it *)
Lemma disjoint_from_belowA : forall (W : list (Z * Z)) a n, Forall (fun iv => snd iv <= a) W -> disjoint_from W a n.
Proof.
  intros W a n HW. induction HW as [|[lo hi] W Hlo HW IH]; cbn [disjoint_from snd] in *; [exact I|].
  split; [right; lia | exact IH].
Qed.

(** the argument across writes below the call's sp *)
Lemma fpr_arg_okA_munch : forall RNG (m m' : mem) sp W w a,
  fpr_arg_okA RNG m sp w a -> munch W m m' -> wmono asegs m m' -> appW W -> Forall (fun iv => snd iv <= sp) W ->
  fpr_arg_okA RNG m' sp w a.
Proof.
  intros RNG m m' sp W w a H MU WM AW HW. destruct a as [s|i|u|d|i|u]; cbn [fpr_arg_okA] in *; try exact H.
  destruct H as (slack & BY & FA & ZL & SL & SP & HI & RG & r & RC & IN & RR). exists slack.
  split; [| repeat (split; [eassumption|]); exists r; split; [eapply rclean_transport; eassumption| split; assumption]].
  eapply bytes_at_transport; [exact BY | exact MU |]. apply disjoint_from_belowA.
  eapply Forall_impl; [| exact HW]. intros [lo hi] H. cbn [snd] in *. lia.
Qed.

(** printf_common's premise for the one argument *)
Lemma pc_argsH_of_fprA : forall RNG (m : mem) sp spc w ws a,
  fpr_arg_okA RNG m sp w a -> spc <= sp -> KHIGH <= sp -> pc_argsH RNG m spc (w :: ws) [a].
Proof.
  intros RNG m sp spc w ws a H Hs KH. cbn [pc_argsH]. split; [| destruct ws; exact I].
  destruct a as [s|i|u|d|i|u]; cbn [fpr_arg_okA pc_argH] in *; try exact I; try contradiction.
  destruct H as (slack & BY & FA & ZL & SL & SP & HI & RG & r & RC & IN & RR).
  right. pose proof (zlength_nonneg' slack) as L0. pose proof (zlength_nonneg' s) as L1.
  split.
  { replace (zb s ++ Z_to_bv 8 0 :: slack) with ((zb s ++ [Z_to_bv 8 0]) ++ slack) in BY by (rewrite <- app_assoc; reflexivity).
    exact (proj1 (proj1 (bytes_at_app _ _ _ _ _) BY)). }
  split; [exact FA|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
  split; [eapply rng_sub'; [exact RG | lia]|].
  exists (r_rlo r), (r_rhi r). split; [| exact RR].
  pose proof (rclean_shclean _ _ RC) as SH. unfold inreg in IN.
  eapply shclean_sub; [exact SH| lia| unfold zlength in *; lia| lia].
Qed.

(** printf_core's premise for the one argument (AsanW/F_printf_iface3.arg_ok3) *)
Lemma args_ok3_of_fprA : forall Fp B BS D DS RNG (m : mem) lo sp spv ap w ws a,
  fpr_arg_okA RNG m sp w a -> spv <= sp -> Fp + 232 <= sp -> B + BS <= sp -> D + DS <= sp -> ap + 8 <= sp -> 0 < sp ->
  args_ok3 Fp B BS D DS RNG m lo spv ap (w :: ws) [a].
Proof.
  intros Fp B BS D DS RNG m lo sp spv ap w ws a H H1 H2 H3 H4 H5 H6. cbn [args_ok3]. split; [| destruct ws; exact I].
  destruct a as [s|i|u|d|i|u]; cbn [fpr_arg_okA arg_ok3] in *; try exact H; try contradiction.
  destruct H as (slack & BY & FA & ZL & SL & SP & HI & RG & r & RC & IN & RR). pose proof (zlength_nonneg' slack) as L0.
  pose proof (zlength_nonneg' s) as L1.
  exists slack. split; [exact BY|]. split; [exact FA|]. split; [exact SL|]. split; [lia|].
  split; [right; lia|]. split; [right; lia|]. split; [right; lia|]. split; [right; lia|]. split; [lia|].
  split; [right; lia|]. split; [exact RG|]. exists r. split; [exact RC|]. split; [exact IN| exact RR].
Qed.

(** implAM read as implAMx (the same run) *)
Lemma implAM_to_xA : forall {St A} RNG (c : M St A) (s : St) Q ms,
  implAM RNG c s Q ms -> implAMx RNG c s (ITreeAU2.epostF (postF RNG Q)) ms.
Proof. intros St A RNG c s Q ms H. exact H. Qed.

(** the leaves of an exception bind, from its parts' leaves; and back *)
Lemma tforall_ebindA : forall {node X Y} (P : exc Y -> Prop) (Px : X -> Prop) (t : itree node (exc X))
    (f : X -> itree node (exc Y)),
  P Unr -> tforall (fun r => match r with Ok a => Px a | Unr => True end) t -> (forall a, Px a -> tforall P (f a)) ->
  tforall P (ebind t f).
Proof.
  intros node X Y P Px t f HU Ht Hf. unfold ebind. eapply tforall_bind; [exact Ht|].
  intros [|a] Ha; [exact HU | exact (Hf a Ha)].
Qed.
Lemma tforall_ebind_invA : forall {node X Y} (P : exc Y -> Prop) (t : itree node (exc X)) (f : X -> itree node (exc Y)),
  tforall P (ebind t f) -> tforall (fun r => match r with Ok a => tforall P (f a) | Unr => True end) t.
Proof.
  intros node X Y P t f. unfold ebind. induction t as [r|n k IH]; intros H; cbn [ITree.bind tforall] in *.
  - destruct r as [|a]; [exact I | exact H].
  - intros x. apply IH. apply H.
Qed.

(** stderr_fprintf's leaves keep the program state (its writes do, D6A/APrintfOutsA.stdio_writev_leavesA) *)
Lemma stderr_pieces_leavesA : forall {St B} ps buf (st : St) (k : list Z -> @M St B) (P : exc (B * St) -> Prop),
  P Unr -> (forall b, tforall P (k b st)) -> tforall P (mbind (stderr_pieces buf ps) k st).
Proof.
  intros St B ps. induction ps as [|p ps IH]; intros buf st k P HU HK; cbn [stderr_pieces].
  - rewrite mbind_mret. apply HK.
  - destruct (INTERNAL_BUFSIZ - zlength buf <? zlength p).
    + change (tforall P (ebind (mbind (stdio_write 2 buf p) (fun _ => stderr_pieces [] ps) st) (fun q => k (fst q) (snd q)))).
      apply (tforall_ebindA P (fun q => tforall P (k (fst q) (snd q)))); [exact HU | | intros a Ha; exact Ha].
      change (tforall (fun r => match r with Ok a => tforall P (k (fst a) (snd a)) | Unr => True end)
                (ebind (stdio_write 2 buf p st) (fun q => stderr_pieces [] ps (snd q)))).
      apply (tforall_ebindA _ (fun q => snd q = st)); [exact I | exact (stdio_writev_leavesA 2 buf p st) |].
      intros q Hq. rewrite Hq.
      apply (tforall_ebind_invA P (stderr_pieces [] ps st) (fun q => k (fst q) (snd q))).
      exact (IH [] st k P HU HK).
    + exact (IH (buf ++ p) st k P HU HK).
Qed.
Lemma stderr_fprintf_leavesA : forall {St} ps (st : St),
  tforall (fun r => match r with Ok q => snd q = st | Unr => True end) (stderr_fprintf ps st).
Proof.
  intros St ps st. unfold stderr_fprintf. apply stderr_pieces_leavesA; [exact I|].
  intros b. exact (stdio_writev_leavesA 2 b [] st).
Qed.

Section FPRI.
  Context {St : Type}.
  Hypothesis PCGH : pcg_stmtH.

  Theorem fprintf_run_seA_ok : fprintf_run_seA_stmt (St:=St).
  Proof.
    unfold fprintf_run_seA_stmt. intros until tail.
    intros FC FL40 WST E63 -> -> PSTR HSS PFX P1 PP FPC AOK ST LO KH SPHI SSP MI FRM ENV RCS RSlo RShi RRS RGstk RGimg.
    (* the model: stderr_fprintf = printf_model's run, then the flush *)
    unfold implAM.
    (* the program state: stderr_fprintf's leaves keep it *)
    eapply ITreeAU2.implF_mono with
      (Q := fun r RNG' ms' =>
              ITreeAU2.epostF (fun p RNG' ms' => RNG' = RNG /\
                fprintf_se_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo canary m (snd p) tt (snd p) ms') r RNG' ms'
              /\ match r with Ok q => snd q = st | Unr => True end).
    2:{ intros [|[[] st']] RNG' ms' [H HS]; [exact I|]. cbn in HS. subst st'. exact H. }
    eapply implF_tforall; [exact (stderr_fprintf_leavesA ps st)|].
    unfold stderr_fprintf.
    apply (stderr_bridgeA ps [] st RNG
             (fun st' RNG' ms' => RNG' = RNG /\ fprintf_se_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo canary m st' tt st' ms')).
    apply (printf_model_outsA OUT_stderr OUTFP_stderr (fmt ++ [0]) [arg] ps r (fun _ => FLUSH_stderrA)); [exact PP|].
    apply (implAM_to_xA RNG _ _ (fun (_ : unit) (bs : list Z * St) ms' =>
             fprintf_se_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo canary m (snd bs) tt (snd bs) ms')).
    (* the walk's facts *)
    unfold FPR_STK_SE in LO.
    pose proof (bv_unsigned_in_range 64 sp) as Rq. unfold bv_modulus in Rq. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in Rq.
    assert (GLO : AddrAU.img_hi <= lo) by (unfold KHIGH in KH; lia).
    assert (AW : appW [(lo, bv_unsigned sp)]%Z) by (apply appW_cons; [right; exact KH| apply appW_nil]).
    assert (AS : ashsafe [(lo, bv_unsigned sp)]%Z) by (apply ashsafe_cons_high; [unfold KHIGH in KH; lia| apply ashsafe_nil]).
    assert (HW : Forall (fun iv => GLOBALS_TOP <= fst iv) [(lo, bv_unsigned sp)]%Z)
      by (unfold GLOBALS_TOP; repeat constructor; cbn [fst]; lia).
    assert (HB : Forall (fun iv => snd iv <= bv_unsigned sp) [(lo, bv_unsigned sp)]%Z) by (repeat constructor; cbn [snd]; lia).
    destruct SSP as [SSP1 SSP2]. unfold got_ssp, ssp_guard in SSP1, SSP2.
    pose proof ENV as ENVc. destruct ENVc as (GOT & RIC & SHB & INI & LAYc & RMEM & RPV & WCS & RRDc & C1 & C2 & C3 & CKP & C5).
    clear RIC SHB LAYc RMEM WCS RRDc C1 C2 C3 C5.
    (*           (r2 port fix, as               's AsanW/I_vfprintf_snA): the stepper reads check_printf at a numeral
       address, so the flag cell's base is restated in addr! form (a numeral; same value) before the split *)
    change (AddrAU.d__ZN11__sanitizer21common_flags_dont_useE + 0x50)
      with (addr! (AddrAU.d__ZN11__sanitizer21common_flags_dont_useE + 0x50)) in CKP.
    recell CKP 0%nat 1%nat [C4 (Z_to_bv 64 0); C1 (Z_to_bv 8 1); CB 3 (repeat (Z_to_bv 8 0) 3)].
    pose proof (munch_refl [(lo, bv_unsigned sp)]%Z m) as MU. pose proof (wmono_refl asegs m) as WM.
    unfold file_cells in FC.
    (* the format's region and musl's prefix string's, as regions *)
    pose proof PSTR as PSTR0. destruct PSTR0 as (FBY & FHF & FA0 & FAH & FRLO & FRHI & FSH & FRR).
    set (rfmt := mkRegion A (A + zlength fmt + 1) FRLO FRHI).
    assert (RCF : rclean m rfmt) by (split; [exact FSH | unfold rfmt; cbn; unfold zlength, GLOBALS_TOP in *; lia]).
    assert (RFM : inreg rfmt A (zlength (fmt ++ [0]))) by (unfold inreg, rfmt, zlength; cbn; rewrite length_app; cbn [length]; lia).
    assert (RRF : rrng RNG rfmt) by (unfold rrng, rfmt; cbn; exact FRR).
    clearbody rfmt. clear FBY FHF FSH FRR.
    destruct PFX as (PUP & PAW & PWS).
    destruct (CalleeSnp6aP.rclean_of_win m CalleeSnp6a.A6A_PFX 9 ltac:(unfold CalleeSnp6a.A6A_PFX; lia) ltac:(lia) PUP PAW)
      as (RCP & _).
    set (rpfx := mkRegion CalleeSnp6a.A6A_PFX (CalleeSnp6a.A6A_PFX + 9) (64 * (CalleeSnp6a.A6A_PFX / 64))
                          (64 * ((CalleeSnp6a.A6A_PFX + 9 + 63) / 64))) in RCP.
    assert (RPF : inreg rpfx AddrAU.a_printf_core_3 9) by (unfold inreg, rpfx; cbn; unfold CalleeSnp6a.A6A_PFX; lia).
    assert (RRP : rrng RNG rpfx) by (unfold rrng, rpfx; cbn [r_rlo r_rhi]; unfold CalleeF6a.win_shad_rng in PWS; exact PWS).
    clearbody rpfx. clear PUP PAW PWS.
    apply implAM_from_evt.
    (* the trampoline's j; ___interceptor_fprintf's frame and its va spill *)
    zstep.
    carve_frame 112%nat ST.
    do 8 zs. do 8 zs.
    call_sp tryinit_spec.
    all: first [ (lazymatch goal with |- evtF _ _ _ _ => idtac end) | eassumption | exact KH | exact RGimg
               | (eapply rng_sub'; [exact RGstk | lia]) | lia
               | match goal with |- ?g => idtac "TRY-OPEN:" g; fail 1 end ].
    zs. if_litF.
    (* the inlined vfprintf interceptor: TryAsanInitFromRtl again *)
    do 3 zs.
    call_sp tryinit_spec.
    all: first [ (lazymatch goal with |- evtF _ _ _ _ => idtac end) | eassumption | exact KH | exact RGimg
               | (eapply rng_sub'; [exact RGstk | lia]) | lia
               | match goal with |- ?g => idtac "TRY2-OPEN:" g; fail 1 end ].
    zs. if_litF.
    (* common_flags()->check_printf *)
    zs. zs. zs. zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.I_printf_lib.unsigned_lit8 by lia. zs. zs. if_lit.
    do 5 zs.
    (* printf_common(ctx, fmt, ap) over the va area at sp - 48 *)
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
      pose proof (ashenv_transport _ _ _ ENV MU WM AS) as ENV1;
      pose proof (pc_str_munch _ _ _ _ _ _ PSTR MU WM AW HW) as PSTR1;
      pose proof (fpr_arg_okA_munch _ _ _ _ _ _ _ AOK MU WM AW HB) as AOK1
    end.
    lazymatch type of FR with rw_cells _ ?mm _ ?cs =>
      let k := eval compute in (length cs - 6)%nat in
      pose proof (proj2 (proj1 (rw_cells_app asegs mm (bv_unsigned sp + -112) (firstn k cs) (skipn k cs))
                    ltac:(rewrite firstn_skipn; exact FR))) as FRV;
      cbn [firstn skipn cells_size csize Nat.add] in FRV;
      assert (VAA2 : bytes_at asegs mm (bv_unsigned sp + -48) (u64s [a2; a3; a4; a5; a6; a7]))
    end.
    { pose proof (rw_cells_bytes_at' _ _ _ _ FRV) as B. replace (bv_unsigned sp + -112 + Z.of_nat 64) with (bv_unsigned sp + -48) in B by lia.
      exact B. }
    clear FRV.
    assert (RVA : rng RNG (bv_unsigned sp + -48) 48) by (eapply rng_sub'; [exact RGstk | lia]).
    call_sp PCGH.
    all: first [ (lazymatch goal with |- evtF _ _ _ _ => idtac end) | reflexivity | exact PSTR1 | exact P1 | exact PP | exact FPC
               | exact VAA2 | exact ENV1 | exact KH | exact RGimg | exact RVA
               | (eapply pc_argsH_of_fprA; [exact AOK1 | lia | unfold KHIGH in *; lia])
               | eassumption | (right; lia) | (eapply rng_sub'; [exact RGstk | lia]) | (unfold PCG_STK; lia) | lia
               | (change (zlength [a2; a3; a4; a5; a6; a7]) with 6; lia)
               | match goal with |- ?g => idtac "PCG-OPEN:" g; fail 1 end ].
    clear ENV1 PSTR1 AOK1.
    (* REAL(vfprintf)(stderr, fmt, ap) *)
    do 8 zs.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
      pose proof (ashenv_transport _ _ _ ENV MU WM AS) as ENV2;
      pose proof (pc_str_munch _ _ _ _ _ _ PSTR MU WM AW HW) as PSTR2;
      pose proof (fpr_arg_okA_munch _ _ _ _ _ _ _ AOK MU WM AW HB) as AOK2;
      pose proof (rclean_transport _ _ _ _ RCS MU WM AW) as RCS2;
      pose proof (rclean_transport _ _ _ _ RCF MU WM AW) as RCF2;
      pose proof (rclean_transport _ _ _ _ RCP MU WM AW) as RCP2
    end.
    lazymatch type of FR with rw_cells _ ?mm _ ?cs =>
      let k := eval compute in (length cs - 6)%nat in
      pose proof (proj2 (proj1 (rw_cells_app asegs mm (bv_unsigned sp + -112) (firstn k cs) (skipn k cs))
                    ltac:(rewrite firstn_skipn; exact FR))) as FRV;
      cbn [firstn skipn cells_size csize Nat.add] in FRV;
      assert (VAA3 : bytes_at asegs mm (bv_unsigned sp + -48) (u64s [a2; a3; a4; a5; a6; a7]))
    end.
    { pose proof (rw_cells_bytes_at' _ _ _ _ FRV) as B. replace (bv_unsigned sp + -112 + Z.of_nat 64) with (bv_unsigned sp + -48) in B by lia.
      exact B. }
    clear FRV.
    destruct PSTR2 as (FBY2 & FHF2 & _).
    (* vfprintf writes stderr's FILE as well *)
    lazymatch type of MU with munch _ ?m0 ?mm =>
      assert (MUw : munch [(lo, bv_unsigned sp); (RSTDERR, RSTDERR + 232)]%Z m0 mm)
        by (eapply munch_weaken; [|exact MU]; unfold sub_fp; intros xw Hxw; cbn [outside] in Hxw |- *; lia)
    end.
    clear MU. rename MUw into MU.
    apply evtF_done. cbv beta.
    eapply implAM_post_evt''.
    { eapply (vfprintf_seA_proof RNG rstk rfmt rpfx) with (A := A) (VA := bv_unsigned sp + -48) (fmt := fmt ++ [0])
        (slots := [a2; a3; a4; a5; a6; a7]) (args := [arg]) (lo := lo) (canary := canary)
        (flags := flags) (mode := mode) (e := e) (wend := wend) (tail := tail).
      all: unfold VF_FRAME, VF_DEPTH, STATIC_SPLIT, GLOBALS_TOP, zlength in *; rewrite ?unsigned_lit by lia.
      all: first [ reflexivity | exact FC | exact FL40 | exact P1 | exact FPC | exact VAA3 | exact ENV2 | exact KH | exact RGimg
                 | exact RCS2 | exact RCF2 | exact RCP2 | exact RFM | exact RPF | exact RSlo | exact RRS | exact RRF | exact RRP
                 | exact RVA | exact FRM
                 | (rewrite zb_app; exact FBY2)
                 | (apply Forall_app; split; [eapply Forall_impl; [|exact FHF2]; intros c Hc; cbv beta in *; lia | repeat constructor; lia])
                 | (eapply args_ok3_of_fprA; [exact AOK2 | unfold KHIGH in *; lia ..])
                 | (match goal with H : stk _ _ ?l ?h |- stk _ _ ?l ?h => exact H end)
                 | (unfold ssp_cells; split; eassumption)
                 | eassumption
                 | (eapply rng_sub'; [exact RGstk | lia]) | lia
                 | (rewrite length_app; cbn [length]; lia)
                 | (cbn [length]; lia)
                 | match goal with |- ?g => idtac "VF-OPEN:" g; fail 1 end ]. }
    clear ENV2 AOK2 RCS2 RCF2 RCP2 VAA3 FBY2 FHF2.
    cbv beta. intros [] bs ms' P. unfold vfprintf_seA_post in P. rewrite ?unsigned_lit in P by lia.
    destruct P as (z5 & z6 & z7 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & z28 & z29 & z30 & z31 & Ft & fc' & m4 & -> &
                   MUc & WMc & MI4 & FRM' & FREG & ST4 & WZ & SSP4 & BS).
    lazymatch type of MUc with munch _ ?mm _ => transport_after_call asegs mm m4 MUc WMc; clear MUc WMc end.
    fix_ret.
    (* the epilogue: ld ra, s0, s1, s2; add sp,sp,112; ret *)
    do 6 zs.
    lazymatch goal with FRc : rw_cells _ _ (bv_unsigned sp + -112)%Z _, STc : stk _ _ lo (bv_unsigned sp + -112)%Z |- _ =>
      release_frame FRc STc (bv_unsigned sp) end.
    try replace (bv_unsigned sp + -112 + 112)%Z with (bv_unsigned sp) by lia. rewrite ?(Z_to_bv_bv_unsigned sp).
    apply evtF_done. cbv beta. unfold fprintf_se_postA. repeat (lazymatch goal with |- ex _ => eexists end).
    split; [cbv delta [mkR]; reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [eassumption|].
    split; [exact WZ|]. split; [exact SSP4|]. reflexivity.
  Qed.
End FPRI.

End CANSEC1.
