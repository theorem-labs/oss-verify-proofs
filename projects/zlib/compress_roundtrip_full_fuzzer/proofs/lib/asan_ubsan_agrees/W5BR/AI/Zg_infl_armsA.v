(* W5BR twin (       ,           ;           s1 (a)):                    RENAME from                         md5                                  *)
(*                         (layer 2, the n = 0 port at B): A's n = 0 delta on this text (my A clone n6/v4        ->
   pkg-w5ad-a6-r2) merged into the B clone below by                    (BASE / THEIRS the two A clones, A -> B tokens
   normalised by                 ; OURS bx/w5bd/g3's B clone); conflicts resolved as noted in bx/w5bd/m3/<name>/.
   NOT tool output any more: the merged text is the source of record. *)
(* TWIN at zlib's DEFAULT allocator words, V class, at B (                                 , the B copy of                    , closed over      ): from                       md5                                 ; global table                    (2 hits); per-file table -. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* [N4a]                     c14 W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_armsA.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (4) *)
(* w5b-carry P4 (          ): W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_armsA.v from cmpb:B/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_armsA.v, source md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Tac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ImageA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.RzCPS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_irep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.P.Z_infl_cost.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_infl_defs.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_infl_loop.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Zg_infl_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeD.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeTY.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeH.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZG_irep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_vmgrow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_ifaceV.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_ifaceVI.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_iimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_defsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_defsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_loopA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
Local Notation bsegs := RtImageB.rtb_psegs.

Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section ARMS.
Variable RT : rt_sig.

Record arms_okG (flush : Z) : Prop := mkArmsG {
  aA_HEAD : arm_cpsg RT flush HEAD PC_HEAD (arm_HEAD ivar_ref) 0;
  aA_DICTID : arm_cpsg RT flush DICTID PC_DICTID (arm_DICTID ivar_ref flush) 0;
  aA_DICT : arm_cpsg RT flush DICT PC_DICT (arm_DICT ivar_ref flush) 0;
  aA_TYPE : arm_cpsg RT flush TYPE PC_TYPE (arm_TYPE ivar_ref flush) 0;
  aA_TYPEDO : arm_cpsg RT flush TYPEDO PC_TYPEDO (arm_TYPEDO ivar_ref flush) 0;
  aA_STORED : arm_cpsJg RT flush STORED PC_STORED (arm_STORED ivar_ref flush) 0;
  aA_COPY_ : arm_cpsJg RT flush COPY_ PC_COPY_ arm_COPY_ 0;
  aA_COPY : arm_cpsJg RT flush COPY PC_COPY arm_COPY 0;
  aA_TABLE : arm_cpsg RT flush TABLE PC_TABLE (arm_TABLE ivar_ref flush) 0;
  aA_LENLENS : arm_cpsg RT flush LENLENS PC_LENLENS (arm_LENLENS ivar_ref flush) 0;
  aA_CODELENS : arm_cpsg RT flush CODELENS PC_CODELENS (arm_CODELENS ivar_ref flush) 0;
  aA_LEN_ : arm_cpsg RT flush LEN_ PC_LEN_ (arm_LEN_ ivar_ref) 0;
  aA_LEN : arm_cpsg RT flush LEN PC_LEN (arm_LEN ivar_ref) 0;
  aA_LENEXT : arm_cpsg RT flush LENEXT PC_LENEXT (arm_LENEXT ivar_ref) 0;
  aA_DIST : arm_cpsg RT flush DIST PC_DIST (arm_DIST ivar_ref) 0;
  aA_DISTEXT : arm_cpsg RT flush DISTEXT PC_DISTEXT (arm_DISTEXT ivar_ref) 0;
  aA_MATCH : arm_cpsg RT flush MATCH PC_MATCH (arm_MATCH ivar_ref) 0;
  aA_LIT : arm_cpsg RT flush LIT PC_LIT arm_LIT 0;
  aA_CHECK : arm_cpsg RT flush CHECK PC_CHECK arm_CHECK 0;
  aA_LENGTH : arm_cpsg RT flush LENGTH PC_LENGTH arm_LENGTH 0;
  aA_DONE : arm_cpsg RT flush DONE PC_DONE arm_DONE 0;
  aA_BAD : arm_cpsg RT flush BAD PC_BAD arm_BAD 0;
  aA_MEM : arm_cpsg RT flush MEM PC_MEM arm_MEM 0
}.

Hypothesis AF : art_facts RT.

Lemma inf_loopG_of_arms : forall flush, arms_okG flush -> forall X w Σ PMc ms,
  vmgrow_stable PMc -> mat_stable PMc -> ix_flush X = flush ->
  IHEAD RT X w Σ ms -> ix_ok X -> IΣ RT X Σ -> WINV w -> ATY (w_s w) -> PATG X w ->
  PHI w < 64 * (ic_avail_in (w_c w) + ic_avail_out (w_c w) + 64) ->
  0 <= rt_credit RT Σ ->
  cps bsegs (ASTA RT Σ PMc (eq ms))
    (fun cf => exists Σ', za_same RT Σ Σ' (0)
               /\ ASTA RT Σ' PMc (LPOSTA RT X Σ' (inf_loop ivar_ref flush w)) cf).
Proof.
  intros flush [H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23].
  exact (inf_loopA_spec RT AF flush H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23).
Qed.
End ARMS.
