(** * ZL2W.RtM3Inst — M3 at the round-trip instance (          ,           ;           s2b, "m3 at RtEnvLX").  NEW.

    RtM3.m3 instantiated at RtMSpec's model ([reff], [rzc_spec cu u2win]), RtEnvLX r3's env / frame / client, and
    RtM2Run's run core ([rcore_c] / [rown_c]) over the G arms' deflate rep (RtM0DRepG: dsrG / dsownG) and M0J/IRep's
    inflate rep (isr / isown).

    Discharged here:
    - the env laws: ZL2L/RtEnvLaws.rt_env_lawsS;
    - the client and frame laws: ZL2L/RtEnvLXClient (the rx lemmas);
    - the rep laws DSR_K / ISR_K: ZL2L/RtRepLX (dsr_k_lx, isr_k_lx);
    - the monad laws MON: by computation ([reff]'s bind / ret / unr / abort are the Spec monad's);
    - the run core's laws: RtM2Run (rcore_c_xport, rcore_c_es, rown_c_es) and RtM2RunCall (rcore_c_call);
    - the harness functions: RtM2RunInit, RtM2DStep (with RtM2IcW's inflate call), RtM2Run's stream_done,
      RtM2RunEnd, and M2-file through RtM2FileTop (with RtM2DStepF).

    Left as NAMED PREMISES, each with its producer (the composition's open rows):
    - the zlib calls' contracts (MEMSET, DINIT, IINIT, DEFLATE, DEFLATEF, INFLATE, DEND, IEND): the M0J G arms
      (GSwitchG / GSwitchFullG / GSwitchFileG and the inflate arms), unit-d / mmap-port /           ;
    - the C library's (MEMCMP, MEMCHR, MEMCPY:             's RtLibcLX); malloc / free are discharged here from
      ZL2L/RtHeapC, under mallocng's two stack floors (CSTK_MALLOC, CSTK_FREE);
    - the whole-file zlib calls (BOUND, COMPRESS2, UNCOMPRESS2): unit-d's compress2 family;
    - the file calls (OPEN, READ, CLOSE):             's open / read / close at RtEnvLX;
    - the file-mode inflate call (ICF): g-residue's RtM2IcF (with the (R) mirror);
    - the instance's stack budgets (HRI, HDS, HIC, HRE, HSD): the walks' frame sizes. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac Arr Bytes FP Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec Require Import Monad Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.P.Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.Gz.GzDefs plain_halts.Gz.GzRel plain_halts.Gz.GzContracts plain_halts.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.GzP.GzCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.RtLoop plain_halts.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require Import RtImage U_rt_entry_plan U_rt_plan_chain RtM2Defs RtM2Kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require Import RtM2Whole RtM2MemDefs RtM2ZDefs RtM2FileDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require Import RtM2DStepFileDefs RtM2ICGenDefs RtM2Run RtEnvLX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtM3 RtM2RunInit RtM2IcW RtM2DStep RtM2RunEnd RtM2RunCall
  RtM2DStepF RtM2FileTop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2L Require Import RtEnvLaws RtEnvLXClient RtRepLX.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.IRep.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.MallocP.RMalloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2L Require RtHeapC.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Z_dkitG.slia_W5R_P_Z_dkitG. (* slia pin (        applier): winner W5R/P/Z_dkitG.v *)
Import ListNotations.
Open Scope Z_scope.
Local Notation psegs := RtImage.rt_psegs.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(* kitfix4 alias stage: Module RMSi := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec expanded *)
(* kitfix4 alias stage: Module RGXi := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRepG expanded *)

Section M3Inst.
Context {CE__ : Ceiling} {RN__ : RunRnd}.

(** the monad laws at the model's effect record: [reff]'s bind / ret / unr / abort are the Spec monad's *)
Lemma mon_reff : rt_eff_spec_monad OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.reff.
Proof. unfold rt_eff_spec_monad. repeat split; intros; reflexivity. Qed.

(** the model's malloc / free are RtHeapC's terms (              's RtMSpec r0 = RtHeapC r1) *)
Lemma e_malloc_reff : forall n, e_malloc OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.reff n = RtHeapC.r_malloc n.
Proof. intros n. reflexivity. Qed.
Lemma e_free_reff : forall p, e_free OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.reff p = RtHeapC.r_free p.
Proof. intros p. reflexivity. Qed.
Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.

Local Notation e := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.reff.
Local Notation z := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.rzc_spec cu u2win).
Local Notation addr := RtEnvLX.raddr.
Local Notation env := RtEnvLX.rt_env.
Local Notation frame := RtEnvLX.rt_frame.
Local Notation client := RtEnvLX.rt_client.
Local Notation dsr := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRepG.dsrG OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr).
Local Notation dsown := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRepG.dsownG OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr).
Local Notation rcore := (rcore_c z addr dsr isr).
Local Notation rown := (rown_c z dsown isown).

(** the instance's stack budgets (the walks' frame sizes) *)
Variable cstk : rt_callee -> Z.
Variable hstk : rt_hcallee -> Z.
Variable zstk : rt_zcallee -> Z.
Variable icstk : Z.
Variable fcstk : Z.
Hypothesis HRI : 0 <= zstk ZMemset /\ 0 <= zstk ZDInit /\ 0 <= zstk ZIInit /\ 0 <= cstk RCMalloc
  /\ 48 + zstk ZMemset <= hstk HRunInit /\ 48 + zstk ZDInit <= hstk HRunInit /\ 48 + zstk ZIInit <= hstk HRunInit
  /\ 48 + cstk RCMalloc <= hstk HRunInit.
Hypothesis HIC : 0 <= zstk ZInflate /\ 0 <= cstk RCMemcmp /\ 64 + zstk ZInflate <= icstk /\ 64 + cstk RCMemcmp <= icstk.
Hypothesis HDS : 0 <= zstk ZDeflate /\ 0 <= icstk /\ 144 + zstk ZDeflate <= hstk HDeflateStep
  /\ 144 + icstk <= hstk HDeflateStep.
Hypothesis HRE : 0 <= zstk ZDEnd /\ 0 <= zstk ZIEnd /\ 0 <= cstk RCFree
  /\ 32 + zstk ZDEnd <= hstk HRunEnd /\ 32 + zstk ZIEnd <= hstk HRunEnd /\ 32 + cstk RCFree <= hstk HRunEnd.
Hypothesis HSD : 16 <= hstk HStreamDone.

(** the callee contracts at the instance (named premises; producers in the header) *)
Hypothesis MEMSET : rt_memset_spec env frame client zstk.
Hypothesis DINIT : rt_dinit_spec z addr env frame client zstk dsr dsown.
Hypothesis IINIT : rt_iinit_spec z addr env frame client zstk isr isown.
Hypothesis DEFLATE : rt_deflate_spec z addr env frame client zstk dsr dsown.
Hypothesis DEFLATEF : rt_deflate_spec_file z addr env frame client zstk dsr dsown.
Hypothesis INFLATE : rt_inflate_spec z addr env frame client zstk isr isown.
Hypothesis DEND : rt_dend_spec z addr env frame client zstk dsr dsown.
Hypothesis IEND : rt_iend_spec z addr env frame client zstk isr isown.
(** malloc / free: ZL2L/RtHeapC at the instance, with mallocng's stack floors *)
Hypothesis CSTK_MALLOC : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.MallocP.RMalloc_iface.RMALLOC_STACK <= cstk RCMalloc.
Hypothesis CSTK_FREE : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.MallocP.RMalloc_iface.RFREE_STACK <= cstk RCFree.
Hypothesis MEMCMP : rt_memcmp_spec addr env frame cstk.
Hypothesis BOUND : rt_bound_spec z addr env frame cstk.
Hypothesis COMPRESS2 : rt_compress2_spec z addr env frame client cstk.
Hypothesis UNCOMPRESS2 : rt_uncompress2_spec z addr env frame client cstk.
Hypothesis MEMCHR : rt_memchr_cspec addr env frame fcstk.
Hypothesis MEMCPY : rt_memcpy_cspec addr env frame fcstk.
Hypothesis OPEN : rt_open_spec e addr env frame (fun _ => fcstk).
Hypothesis READ : rt_read_spec e addr env frame (fun _ => fcstk).
Hypothesis CLOSE : rt_close_spec e addr env frame (fun _ => fcstk).
(** the streaming-file pass's fstat, getcwd and __errno_location ([EA] the errno cell) *)
Hypothesis FSTAT : rt_fstat_spec e addr env frame client (fun _ => fcstk).
Variable EA : Z.
Hypothesis GETCWD : rt_getcwd_spec e addr env frame client (fun _ => fcstk) EA.
Hypothesis ERRNO : rt_errno_spec addr env frame (fun _ => fcstk) EA.
(** the file-mode inflate call (g-residue's RtM2IcF), at each comparison invariant *)
Hypothesis ICF : forall (fd : Z) (eb : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr),
  ic_gen_spec e z addr env frame client dsr isr dsown isown icstk
    (fun r s m R => es_rel addr (m_es z r) 0 m R /\ RtM2FileDefs.fcmp z addr fd eb r s m R) [] [(eb, RT_PIECE_MAX)].

(** the rep laws at the instance *)
Lemma dsr_k_inst : forall ds m m' S, dsr ds m S -> keeps psegs ((S + 48, S + 112) :: fp_of addr (dsown ds)) m m' ->
  dsr ds m' S.
Proof. exact dsr_k_lx. Qed.
Lemma isr_k_inst : forall is m m' S, isr is m S -> keeps psegs ((S + 48, S + 112) :: fp_of addr (isown is)) m m' ->
  isr is m' S.
Proof. exact isr_k_lx. Qed.

Lemma malloc_inst : rt_malloc_spec e addr env frame cstk.
Proof. eapply RtHeapC.rt_malloc_ok; first [exact e_malloc_reff| eassumption]. Qed.
Lemma free_inst : rt_free_spec e addr env frame cstk.
Proof. eapply RtHeapC.rt_free_ok; first [exact e_free_reff| eassumption]. Qed.

Ltac inst_hyp :=
  first [ exact rt_env_lawsS | exact mon_reff | exact dsr_k_inst | exact isr_k_inst
        | exact rx_cmono | exact rx_cstate | exact rx_csub | exact rx_cframe | exact rx_cown | exact rx_fclient
        | exact rx_fdrop | exact rx_fdrop2 | exact rx_cwl | exact malloc_inst | exact free_inst | eassumption ].

Lemma rcx_inst : rcore_xport z addr rcore rown.
Proof. eapply rcore_c_xport; inst_hyp. Qed.
Lemma rce_inst : rcore_es z rcore.
Proof. eapply rcore_c_es; inst_hyp. Qed.
Lemma roe_inst : rown_es z rown.
Proof. eapply rown_c_es; inst_hyp. Qed.

Lemma runinit_inst : rt_run_init_spec e z addr env frame client hstk rcore rown.
Proof. eapply RtM2RunInit.rt_run_init_c; inst_hyp. Qed.
Lemma sdone_inst : rt_stream_done_spec e z addr env frame hstk rcore rown.
Proof. eapply rt_stream_done_c; inst_hyp. Qed.
Lemma runend_inst : rt_run_end_spec e z env frame client hstk rcore rown.
Proof. eapply RtM2RunEnd.rt_run_end_c; inst_hyp. Qed.
Lemma ic_inst : RtM2IcW.ic_whole_spec_gen e z addr env frame client dsr isr dsown isown icstk (fun _ => True).
Proof. eapply RtM2IcW.ic_whole; inst_hyp. Qed.
Lemma defstep_inst : rt_deflate_step_spec e z addr env frame client hstk rcore rown.
Proof. eapply RtM2DStep.rt_deflate_step_c; first [exact ic_inst| inst_hyp]. Qed.

(** M2-file: RtM2FileTop over RtM2DStepF at each comparison invariant (fcmp's two laws from RtM2FileDefs) *)
Lemma rcc_inst : forall c r s s' m m' sp X R PL,
  rcore r s m R PL -> frame c s s' m m' sp X -> client c s sp R RT_ES ->
  disjoint_from X R RT_ES -> keeps psegs (fp_of addr (rown r)) m m' ->
  rcore r s' m' R PL.
Proof. intros. eapply RtM2RunCall.rcore_c_call; inst_hyp. Qed.

Lemma dstepf_inst : forall (fd : Z) (eb : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr),
  rt_deflate_step_file_spec e z addr env frame client hstk rcore rown (RtM2FileDefs.fcmp z addr fd eb)
    [(eb, RT_PIECE_MAX)].
Proof.
  intros fd eb. eapply RtM2DStepF.rt_deflate_step_file_c;
    first [ exact (ICF fd eb)
          | (unfold fcmp_stable; intros; eapply RtM2FileDefs.fcmp_keep; eassumption)
          | (unfold fcmp_home; intros; eapply RtM2FileDefs.fcmp_in_home; eassumption)
          | inst_hyp ].
Qed.

Lemma m2file_inst : RtM3.m2_file_stmt e z env frame client cstk hstk fcstk.
Proof.
  eapply RtM2FileTop.m2_file;
    first [ exact rt_env_lawsS | exact rcx_inst | exact rce_inst | exact roe_inst | exact rcc_inst
          | exact runinit_inst | exact sdone_inst | exact runend_inst | exact dstepf_inst | inst_hyp ].
Qed.

(** M3 at the instance *)
Theorem m3_inst : forall (fuel : nat)
    (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : rt_cl) (s : PState) (lo D SZ : Z) (bs : list byte),
  env c s m [] sp tp lo -> frm0 fc -> bv_unsigned sp mod 16 = 0 -> bv_unsigned sp < 2 ^ 62 ->
  0 <= lo -> lo + 32 <= bv_unsigned sp - 992 ->
  (forall k, 0 <= cstk k /\ lo + cstk k <= bv_unsigned sp - 992) ->
  (forall h, 0 <= hstk h /\ lo + hstk h <= bv_unsigned sp - 992) ->
  0 <= fcstk /\ lo + fcstk <= bv_unsigned sp - 992 ->
  0 < D -> 0 <= SZ -> D + SZ + 8 <= lo ->
  ro_cells psegs m D (map C1 bs) -> length bs = Z.to_nat SZ -> client c s sp D SZ ->
  implM psegs (rt_fuzz_one e z fuel (map (fun b => bv_unsigned b) bs)) s
    (RtM3.m3_post env frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz D) (wz SZ) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz rt_entry_entry) fc None m (seg_rom psegs)).
Proof using CE__ RN__ cu u2win cstk hstk zstk icstk fcstk HRI HIC HDS HRE HSD MEMSET DINIT IINIT DEFLATE DEFLATEF INFLATE DEND IEND CSTK_MALLOC CSTK_FREE MEMCMP BOUND COMPRESS2 UNCOMPRESS2 MEMCHR MEMCPY OPEN READ CLOSE FSTAT EA GETCWD ERRNO ICF.
  intros. eapply (@RtM3.m3 _ _ _ e z addr env frame client cstk hstk rcore rown);
    first [ exact rt_env_lawsS | exact rcx_inst | exact rce_inst | exact roe_inst | exact runinit_inst
          | exact defstep_inst | exact sdone_inst | exact runend_inst | exact m2file_inst | inst_hyp ].
Qed.

End M3Inst.
