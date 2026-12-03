(* w5b-carry (          ): A/StartupRtA.v, from W5A md5                                  *)
(*                    (          s1): startup_gzW's twin at the round trip's RtImageB (W5A world), from gzio's               (the XENVA form; the W form needs gzio-driver texts). gzio's name premise is replaced by a file-system premise P the main walk chooses. Ported by                           , then the P edits by hand. *)
(** * GzA.StartupGz — gzio_fuzzer's ASan start-up, GzAT/GzHaltsA's [STARTUP] (              ,           ).

    Compress tier 1's start-up composition (A/TopA_start.asan_startup_gen, A/TopA.topA_holes) at gzio's patched
    certificate (AS/AsanStartupCert, AS/StartupHSAsan), with two changes:
    - the name premise: GzHaltsA's main-entry hypothesis gives the realization only on a file system [fs] with
      [gzio_name_ok fs /\ gzio_name_canon fs].  The holes are therefore proved for such an [fs] only
      ([topGz_holes]), and the start-up theorem reads them at the input's file system only ([asan_startup_P]),
      which is where compress's proof reads them too;
    - the empty trace: compress's proof takes [T argv fs []] for every [fs].  Here the holes carry [T] with the
      empty trace added ([t_or_nil]), which every hole realizes as soon as it realizes [T]; [T]'s own empty trace is
      needed once, at the input ([T_NIL]).

    The budget is [source_alloc_limit], which is gzio's [AsanInit.LIMIT], so compress's [asan_startup_gen] text
    applies at it directly (A/TopA_start's [asan_startup_lim] is not used: its hole hypothesis has no place for the
    name premise). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.World.Tgt_compress_roundtrip_full_fuzzer_both.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import MState Mem Frame Cells Step Arr Exec ImageA RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec Require Import Prelim Canon Stdio.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_iodefs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.X_xdefs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.L_libA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.PropExec.
Local Instance sgz_fx : PropExec.FPState := PropExec.fx0.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.ShapeAlg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.SpinAlg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.AgentLib.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.AsanAcct.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.AS.AsanAcctImages.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.AxSymExec3.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.AxSymExec3Sound.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.AxSymRun3.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.AS.AsanPlanCore.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.AS.AsanPlan.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.AS.AsanPlanSound.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.AS.AsanPlanSound2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.AS.AsanPlanImages.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.AS.AsanInit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.AS.AsanTablesA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.AS.AsanNodesIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.AS.AsanNodesMmA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.AS.AsanNodesMmB.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.AS.SumsAsanClose.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.AS.AsanNodesStartX.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.AS.AsanNodesStartXAsan.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.AS.AsanSmearA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.AS.AsanHeapSortA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.AS.AsanStartup.
(*                      the certificate is the CONFIG_RSEQ family of          's Db3c (was StartupHSAsan /
   StartupPlanAsan / AsanStartupCert) *)
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.AS.AsanStartupCertRz.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.HandoffKit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.HandoffStart.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.HandoffImage.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.HandoffArgv.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.HandoffCLX.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.HandoffA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_state.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_rep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_init.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_init_mem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.HandoffRT.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.HandoffLIB.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.TopA_start.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.StartupRtACert.
(* the round trip's image binding, as in every W5A carry (Lib.ImageA's asegs is gzio's image) *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
Local Notation asegs := RtImageB.rtb_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import AX2. Import AX2S. Import AP. Import APS.
Open Scope Z_scope.

(* (A/TopA_start's sd_holes_only, cs_ok_inp and init_cfg_gen are compress's start-up lemmas, used as they are) *)

(** [T] with the empty trace added: what each hole is asked to realize. *)
Definition t_or_nil (T : TSet) : TSet := fun tr => tr = [] \/ T tr.

Lemma t_or_nil_eq : forall T : TSet, T [] -> t_eq (t_or_nil T) T.
Proof. intros T HT tr. unfold t_or_nil. split; [intros [->|H]; assumption | intros H; right; exact H]. Qed.

Lemma asan_segtop : img_hi ASAN_A = SEGTOP_A.
Proof. reflexivity. Qed.
Lemma asan_shoff : shadow_off ASAN_A = SHB.
Proof. reflexivity. Qed.
Lemma asan_lim : AsanInit.LIMIT = VMLIMIT.
Proof. reflexivity. Qed.

(*                    (tid (b)): check_sound's plan predicate holds of the start-up plan: every hole is after its one
   set_tid, which is outside every loop / via.                       for both CONFIG_RSEQ plans of Db3c. *)
Lemma startup_tidok : forall r : bool, tidok false false (startup_plan_r r) = true.
Proof. intros [|]; vm_compute; reflexivity. Qed.

(*                     (lps         ): Section StartupGz (topGz_holes, asan_startup_P, asan_startup_P_lim) and the
   tops startup_rtA, startup_rtA_lim, startup_rtA_target are REMOVED.  They were stated on the old launch (SINV0 /
   argH0 over ph sp rdraw brk0 argv envp uid hw, START without cwd, the start-up over the image list only) and
   proved through lemmas lps          no longer has (cs_ok_inp, init_cfg_gen; TopA_start's note); their only users
   were StartupRtAM / AH / AI's old tops (also removed).  The start-up over the run's list is StartupRtA5's Section
   StartupCert (certificate as Section hypotheses until a certificate with its holes at main exists). *)
