(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtM3UInst — M3 on the UBSan image at the round-trip instance (       ,           ;           s2 /       
      s2   ; the UBSan twin of           's RtM3Inst).  NEW.

    RtM3U.m3u instantiated at RtMSpec's model ([reff], [rzc_spec cu u2win]) and RtEnvLXU's env / frame / client (the
    lx world of W5U/U at RtImageU), with RtM2URun's run core ([rcore_c] / [rown_c]) over the stream reps [dsr] /
    [isr] (their keep laws DSR_K / ISR_K).

    Discharged here:
    - the env laws: ZL2L/RtEnvLawsU.rt_env_lawsS;
    - the client and frame laws: ZL2L/RtEnvLXClientU (the rx lemmas);
    - the monad laws: by computation;
    - malloc / free: ZL2L/RtHeapCU (malloc under the named slot RMALLOC62, note-1726);
    - the run core and every harness function: RtM2URun, RtM2URunCall, RtM2URunInit, RtM2UDStep (with RtM2UIcW),
      RtM2URun's stream_done, RtM2URunEnd, and M2-file through RtM2UFileTop (with RtM2UDStepF).

    Left as NAMED PREMISES, each with its producer:
    - the stream reps and their keep laws (DSR_K, ISR_K):        's UBSan twins of RtM0DRepG.dsrG (over W5V/U/Z_drepG)
      and M0J/IRep.isr (over W5W/U/Z_irep); RtRepLXU (       ) proves the keep laws;
    - the zlib calls' contracts (MEMSET, DINIT, IINIT, DEFLATE, DEFLATEF, INFLATE, DEND, IEND):        's M0J UBSan
      twins; MEMSET from        's RtLibcLXU (P1);
    - the C library's (MEMCMP, MEMCHR, MEMCPY) and the file calls (OPEN, READ, CLOSE):        's P1;
    - the whole-file zlib calls (BOUND, COMPRESS2, UNCOMPRESS2):        's RtCallee* UBSan twins;
    - the file-mode inflate call (ICF): RtM2UIcF.ic_file at the instance (       , RtM3UInstZ);
    - rt_settings_decode on this image (SD):        's package ubsan-sd-r1;
    - the malloc slot RMALLOC62 (note-1726);
    - the instance's stack budgets (HRI, HDS, HIC, HRE, HSD, CSTK_MALLOC, CSTK_FREE):        's RtStkInstU. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes ubsan_halts.Lib.FP ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad
  ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts Core.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzP.GzCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop Core.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZL2W.RtImageU
  Ubsan.ZL2W.UU_rt_entry_plan Ubsan.ZL2W.UU_rt_plan_chain Ubsan.ZL2W.RtM2UDefs Ubsan.ZL2W.RtM2UKit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.ZL2W.RtM2UWhole
  Ubsan.ZL2W.RtM2UMemDefs Ubsan.ZL2W.RtM2UZDefs Ubsan.ZL2W.RtM2UFileDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.ZL2W.RtM2UDStepFileDefs
  Ubsan.ZL2W.RtM2UICGenDefs Ubsan.ZL2W.RtM2URun Ubsan.ZL2W.RtEnvLXU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.ZL2W.UU_rt_settings_decode
  UbsanHalts.ZL2W.RtTopUStmt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.ZL2W.RtM3U Ubsan.ZL2W.RtM2URunInit
  Ubsan.ZL2W.RtM2UIcW Ubsan.ZL2W.RtM2UDStep Ubsan.ZL2W.RtM2URunEnd Ubsan.ZL2W.RtM2URunCall Ubsan.ZL2W.RtM2UDStepF
  Ubsan.ZL2W.RtM2UFileTop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.ZL2L.RtEnvLawsU
  Ubsan.ZL2L.RtEnvLXClientU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require NoAsan.ZL2.RtMSpec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5U.MallocU.RMalloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.ZL2L.RtHeapCU.
Import ListNotations.
Open Scope Z_scope.
Local Notation psegs := RtImageU.rtu_psegs.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).


Section M3UInst.
Context {CE__ : Ceiling} {RN__ : RunRnd}.

(** the monad laws at the model's effect record: [reff]'s bind / ret / unr / abort are the Spec monad's *)
Lemma mon_reffU : rt_eff_spec_monad OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.NoAsan.ZL2.RtMSpec.reff.
Proof. unfold rt_eff_spec_monad. repeat split; intros; reflexivity. Qed.

(** the model's malloc / free are RtHeapCU's terms (Spec/Prog's raw_malloc / raw_free, as on plain) *)
Lemma e_malloc_reffU : forall n, e_malloc
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.NoAsan.ZL2.RtMSpec.reff n = RtHeapCU.r_malloc n.
Proof. intros n. reflexivity. Qed.
Lemma e_free_reffU : forall p, e_free OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.NoAsan.ZL2.RtMSpec.reff p
  = RtHeapCU.r_free p.
Proof. intros p. reflexivity. Qed.
Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.

Local Notation e := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.NoAsan.ZL2.RtMSpec.reff.
Local Notation z := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.NoAsan.ZL2.RtMSpec.rzc_spec cu u2win).
Local Notation addr := RtEnvLXU.raddr.
Local Notation env := RtEnvLXU.rt_env.
Local Notation frame := RtEnvLXU.rt_frame.
Local Notation client := RtEnvLXU.rt_client.

(** the stream reps:        's UBSan twins of RtM0DRepG.dsrG / M0J/IRep.isr (named; their keep laws are RtRepLXU's) *)
Variable dsr : zDS z -> mem -> Z -> Prop.
Variable isr : zIS z -> mem -> Z -> Prop.
Variable dsown : zDS z -> list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.NoAsan.ZL2.RtMSpec.gptr * Z).
Variable isown : zIS z -> list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.NoAsan.ZL2.RtMSpec.gptr * Z).
Hypothesis DSR_K : forall ds m m' S, dsr ds m S -> keeps psegs ((S + 48, S + 112) :: fp_of addr (dsown ds)) m m' ->
  dsr ds m' S.
Hypothesis ISR_K : forall is m m' S, isr is m S -> keeps psegs ((S + 48, S + 112) :: fp_of addr (isown is)) m m' ->
  isr is m' S.

Local Notation rcore := (rcore_c z addr dsr isr).
Local Notation rown := (rown_c z dsown isown).

(** the instance's stack budgets (the walks' frame sizes; RtStkInstU) *)
Variable cstk : rt_callee -> Z.
Variable hstk : rt_hcallee -> Z.
Variable zstk : rt_zcallee -> Z.
Variable icstk : Z.
Variable fcstk : Z.
Hypothesis HRI : 0 <= zstk ZMemset /\ 0 <= zstk ZDInit /\ 0 <= zstk ZIInit /\ 0 <= cstk RCMalloc
  /\ 48 + zstk ZMemset <= hstk HRunInit /\ 48 + zstk ZDInit <= hstk HRunInit /\ 48 + zstk ZIInit <= hstk HRunInit
  /\ 48 + cstk RCMalloc <= hstk HRunInit.
Hypothesis HIC : 0 <= zstk ZInflate /\ 0 <= cstk RCMemcmp /\ 64 + zstk ZInflate <= icstk /\ 64 + cstk RCMemcmp <= icstk.
(* the UBSan deflate_step frame is 160 bytes (RtM2UDStep / RtM2UDStepF HDS), plain's 144 *)
Hypothesis HDS : 0 <= zstk ZDeflate /\ 0 <= icstk /\ 160 + zstk ZDeflate <= hstk HDeflateStep
  /\ 160 + icstk <= hstk HDeflateStep.
Hypothesis HRE : 0 <= zstk ZDEnd /\ 0 <= zstk ZIEnd /\ 0 <= cstk RCFree
  /\ 32 + zstk ZDEnd <= hstk HRunEnd /\ 32 + zstk ZIEnd <= hstk HRunEnd /\ 32 + cstk RCFree <= hstk HRunEnd.
(* RtM2URun's form (plain's RtM3Inst asks 16 <=) *)
Hypothesis HSD : 0 <= hstk HStreamDone.

(** the callee contracts at the instance (named premises; producers in the header) *)
Hypothesis MEMSET : rt_memset_spec env frame client zstk.
Hypothesis DINIT : rt_dinit_spec z addr env frame client zstk dsr dsown.
Hypothesis IINIT : rt_iinit_spec z addr env frame client zstk isr isown.
Hypothesis DEFLATE : rt_deflate_spec z addr env frame client zstk dsr dsown.
Hypothesis DEFLATEF : rt_deflate_spec_file z addr env frame client zstk dsr dsown.
Hypothesis INFLATE : rt_inflate_spec z addr env frame client zstk isr isown.
Hypothesis DEND : rt_dend_spec z addr env frame client zstk dsr dsown.
Hypothesis IEND : rt_iend_spec z addr env frame client zstk isr isown.
(** malloc / free: ZL2L/RtHeapCU at the instance, with mallocng's stack floors and the slot RMALLOC62 *)
Hypothesis CSTK_MALLOC : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5U.MallocU.RMalloc_iface.RMALLOC_STACK <= cstk RCMalloc.
Hypothesis CSTK_FREE : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5U.MallocU.RMalloc_iface.RFREE_STACK <= cstk RCFree.
Hypothesis RMALLOC62 : RtHeapCU.rmalloc_stmt62.
Hypothesis MEMCMP : rt_memcmp_spec addr env frame cstk.
Hypothesis BOUND : rt_bound_spec z addr env frame cstk.
Hypothesis COMPRESS2 : rt_compress2_spec z addr env frame client cstk.
Hypothesis UNCOMPRESS2 : rt_uncompress2_spec z addr env frame client cstk.
Hypothesis MEMCHR : rt_memchr_cspec addr env frame fcstk.
Hypothesis MEMCPY : rt_memcpy_cspec addr env frame fcstk.
Hypothesis OPEN : rt_open_spec e addr env frame (fun _ => fcstk).
Hypothesis READ : rt_read_spec e addr env frame (fun _ => fcstk).
Hypothesis CLOSE : rt_close_spec e addr env frame (fun _ => fcstk).
(*          (          ,              A2): the v6 file pass's fstat / getcwd / errno contracts (as the plain twin
   RtM3Inst v6) and UBSan's errno pointer checks (EA_OK, RtM2UFile) *)
Hypothesis FSTAT : rt_fstat_spec e addr env frame client (fun _ => fcstk).
Variable EA : Z.
Hypothesis GETCWD : rt_getcwd_spec e addr env frame client (fun _ => fcstk) EA.
Hypothesis ERRNO : rt_errno_spec addr env frame (fun _ => fcstk) EA.
Hypothesis EA_OK : 0 < EA /\ EA mod 4 = 0.
(** the file-mode inflate call (RtM2UIcF), at each comparison invariant *)
Hypothesis ICF : forall (fd : Z) (eb :
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.NoAsan.ZL2.RtMSpec.gptr),
  ic_gen_spec e z addr env frame client dsr isr dsown isown icstk
    (fun r s m R => es_rel addr (m_es z r) 0 m R /\ RtM2UFileDefs.fcmp z addr fd eb r s m R) [] [(eb, RT_PIECE_MAX)].
(** rt_settings_decode on this image (       's ubsan-sd-r1) *)
Hypothesis SD : UU_rt_settings_decode.rtu_settings_decode_stmt.

Lemma malloc_instU : rt_malloc_spec e addr env frame cstk.
Proof. eapply RtHeapCU.rt_malloc_ok; first [exact e_malloc_reffU| eassumption]. Qed.
Lemma free_instU : rt_free_spec e addr env frame cstk.
Proof. eapply RtHeapCU.rt_free_ok; first [exact e_free_reffU| eassumption]. Qed.

Ltac inst_hyp :=
  first [ exact rt_env_lawsS | exact mon_reffU | exact DSR_K | exact ISR_K
        | exact rx_cmono | exact rx_cstate | exact rx_csub | exact rx_cframe | exact rx_cown | exact rx_fclient
        | exact rx_fdrop | exact rx_fdrop2 | exact rx_cwl | exact malloc_instU | exact free_instU | eassumption ].

Lemma rcx_instU : rcore_xport z addr rcore rown.
Proof. eapply rcore_c_xport; inst_hyp. Qed.
Lemma rce_instU : rcore_es z rcore.
Proof. eapply rcore_c_es; inst_hyp. Qed.
Lemma roe_instU : rown_es z rown.
Proof. eapply rown_c_es; inst_hyp. Qed.

Lemma runinit_instU : rt_run_init_spec e z addr env frame client hstk rcore rown.
Proof. eapply RtM2URunInit.rt_run_init_c; inst_hyp. Qed.
Lemma sdone_instU : rt_stream_done_spec e z addr env frame hstk rcore rown.
Proof. eapply rt_stream_done_c; inst_hyp. Qed.
Lemma runend_instU : rt_run_end_spec e z env frame client hstk rcore rown.
Proof. eapply RtM2URunEnd.rt_run_end_c; inst_hyp. Qed.
Lemma ic_instU : RtM2UIcW.ic_whole_spec_gen e z addr env frame client dsr isr dsown isown icstk (fun _ => True).
Proof. eapply RtM2UIcW.ic_whole; inst_hyp. Qed.
Lemma defstep_instU : rt_deflate_step_spec e z addr env frame client hstk rcore rown.
Proof. eapply RtM2UDStep.rt_deflate_step_c; first [exact ic_instU| inst_hyp]. Qed.

(** M2-file: RtM2UFileTop over RtM2UDStepF at each comparison invariant (fcmp's two laws from RtM2UFileDefs) *)
Lemma rcc_instU : forall c r s s' m m' sp X R PL,
  rcore r s m R PL -> frame c s s' m m' sp X -> client c s sp R RT_ES ->
  disjoint_from X R RT_ES -> keeps psegs (fp_of addr (rown r)) m m' ->
  rcore r s' m' R PL.
Proof. intros. eapply RtM2URunCall.rcore_c_call; inst_hyp. Qed.

Lemma dstepf_instU : forall (fd : Z) (eb :
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.NoAsan.ZL2.RtMSpec.gptr),
  rt_deflate_step_file_spec e z addr env frame client hstk rcore rown (RtM2UFileDefs.fcmp z addr fd eb)
    [(eb, RT_PIECE_MAX)].
Proof.
  intros fd eb. eapply RtM2UDStepF.rt_deflate_step_file_c;
    first [ exact (ICF fd eb)
          | (unfold fcmp_stable; intros; eapply RtM2UFileDefs.fcmp_keep; eassumption)
          | (unfold fcmp_home; intros; eapply RtM2UFileDefs.fcmp_in_home; eassumption)
          | inst_hyp ].
Qed.

Lemma m2file_instU : RtM3U.m2u_file_stmt e z env frame client cstk hstk fcstk.
Proof.
  eapply RtM2UFileTop.m2u_file;
    first [ exact rt_env_lawsS | exact rcx_instU | exact rce_instU | exact roe_instU | exact rcc_instU
          | exact runinit_instU | exact sdone_instU | exact runend_instU | exact dstepf_instU | inst_hyp ].
Qed.

(** M3 on the UBSan image at the instance *)
Theorem m3u_inst : forall (fuel : nat)
    (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : rt_cl) (s : PState) (lo D SZ : Z) (bs : list byte),
  env c s m [] sp tp lo -> frm0 fc -> bv_unsigned sp mod 16 = 0 -> bv_unsigned sp < 2 ^ 62 ->
  0 <= lo -> lo + 48 <= bv_unsigned sp - 1008 ->
  (forall k, 0 <= cstk k /\ lo + 16 + cstk k <= bv_unsigned sp - 1008) ->
  (forall h, 0 <= hstk h /\ lo + hstk h <= bv_unsigned sp - 1008) ->
  0 <= fcstk /\ lo + fcstk <= bv_unsigned sp - 1008 ->
  0 < D -> 0 <= SZ -> D + SZ + 8 <= lo ->
  ro_cells psegs m D (map C1 bs) -> length bs = Z.to_nat SZ -> client c s sp D SZ ->
  implM psegs (rt_fuzz_one e z fuel (map (fun b => bv_unsigned b) bs)) s
    (RtM3U.m3u_post env frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz D) (wz SZ) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz rtu_entry_entry) fc None m (seg_rom psegs)).
Proof.
  intros. eapply (@RtM3U.m3u _ _ _ e z addr env frame client cstk hstk rcore rown);
    first [ exact rt_env_lawsS | exact rcx_instU | exact rce_instU | exact roe_instU | exact runinit_instU
          | exact defstep_instU | exact sdone_instU | exact runend_instU | exact m2file_instU | exact SD
          | inst_hyp ].
Qed.

(** the same, as the top's statement form (ZL2W/RtTopUStmt.m3u_inst_stmt): the two agree word for word *)
Corollary m3u_inst_stmt_ok : RtTopUStmt.m3u_inst_stmt cu u2win cstk hstk fcstk.
Proof using CE__ RN__ cu u2win dsr isr dsown isown DSR_K ISR_K cstk hstk zstk icstk fcstk HRI HIC HDS HRE MEMSET DINIT IINIT DEFLATE DEFLATEF INFLATE DEND IEND CSTK_MALLOC CSTK_FREE RMALLOC62 MEMCMP BOUND COMPRESS2 UNCOMPRESS2 MEMCHR MEMCPY OPEN READ CLOSE FSTAT EA GETCWD ERRNO EA_OK ICF SD. exact m3u_inst. Qed.

End M3UInst.
