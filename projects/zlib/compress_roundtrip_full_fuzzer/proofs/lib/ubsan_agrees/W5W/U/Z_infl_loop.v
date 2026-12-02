(*         restore_r1: the       TACTIC text restored over         's conv_large_r1 text; hex and decimal literals moved old ubsan link -> v6 by reloc_map_r3 *)
(* W5W (                  , the UBSan bridge):        's N4 step (W5N/P/Z_infl_loop.v md5                                  over W5R/P/Z_infl_loop.v) on W5V/U/Z_infl_loop.v md5                                 , by declaration blocks: blocks N4 left as they were keep W5V's text (KReplay records); blocks N4 changed are W5N's, renamed to the U trees and marked [N4->U] (                 r2). *)
(* W5V (                  , the UBSan bridge): copy of                     md5                                 ; module paths of W5U's Z_drep / Z_irep dependents moved to W5V; in W5V, Z_ZCALLOC / Z_ZCFREE are the stream's allocator words, the harness's rt_zalloc         / rt_zfree         (             , after unit-d's                     ). *)
(* w5u-carry (       ): U/Z_infl_loop.v, source md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_ikit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZIface InflateState InflateArms Inflate RefInflateSafeD RefInflateSafeTY RefInflateSafeS1 RefInflateSafeS2.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib.Step.slia ::=
  first [ exact I | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_defs.k1i_isep_fast | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_defs.k1i_side
        | solve [ repeat (match goal with |- _ /\ _ => split end);
                  first [ exact I | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_defs.k1i_isep_fast | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_defs.k1i_side | lia | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_defs.isep ] ]
        | lia ].
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Section Loop.
Variable flush : Z.

Ltac disp_at := intros [s c r] H; cbn [w_s] in H; unfold dispatch, abind, gs; cbn [w_s]; rewrite H; reflexivity.

Hypothesis A_HEAD : arm_stmt flush HEAD PC_HEAD (arm_HEAD ivar_ref).
Hypothesis A_DICTID : arm_stmt flush DICTID PC_DICTID (arm_DICTID ivar_ref flush).
Hypothesis A_DICT : arm_stmt flush DICT PC_DICT (arm_DICT ivar_ref flush).
Hypothesis A_TYPE : arm_stmt flush TYPE PC_TYPE (arm_TYPE ivar_ref flush).
Hypothesis A_TYPEDO : arm_stmt flush TYPEDO PC_TYPEDO (arm_TYPEDO ivar_ref flush).
Hypothesis A_STORED : arm_stmt flush STORED PC_STORED (arm_STORED ivar_ref flush).
Hypothesis A_COPY_ : arm_stmt flush COPY_ PC_COPY_ arm_COPY_.
Hypothesis A_COPY : arm_stmt flush COPY PC_COPY arm_COPY.
Hypothesis A_TABLE : arm_stmt flush TABLE PC_TABLE (arm_TABLE ivar_ref flush).
Hypothesis A_LENLENS : arm_stmt flush LENLENS PC_LENLENS (arm_LENLENS ivar_ref flush).
Hypothesis A_CODELENS : arm_stmt flush CODELENS PC_CODELENS (arm_CODELENS ivar_ref flush).
Hypothesis A_LEN_ : arm_stmt flush LEN_ PC_LEN_ (arm_LEN_ ivar_ref).
Hypothesis A_LEN : arm_stmt flush LEN PC_LEN (arm_LEN ivar_ref).
Hypothesis A_LENEXT : arm_stmt flush LENEXT PC_LENEXT (arm_LENEXT ivar_ref).
Hypothesis A_DIST : arm_stmt flush DIST PC_DIST (arm_DIST ivar_ref).
Hypothesis A_DISTEXT : arm_stmt flush DISTEXT PC_DISTEXT (arm_DISTEXT ivar_ref).
Hypothesis A_MATCH : arm_stmt flush MATCH PC_MATCH (arm_MATCH ivar_ref).
Hypothesis A_LIT : arm_stmt flush LIT PC_LIT arm_LIT.
Hypothesis A_CHECK : arm_stmt flush CHECK PC_CHECK arm_CHECK.
Hypothesis A_LENGTH : arm_stmt flush LENGTH PC_LENGTH arm_LENGTH.
Hypothesis A_DONE : arm_stmt flush DONE PC_DONE arm_DONE.
Hypothesis A_BAD : arm_stmt flush BAD PC_BAD arm_BAD.
Hypothesis A_MEM : arm_stmt flush MEM PC_MEM arm_MEM.

Ltac disp_case HARM HDISP EM M GA HMEM :=
  rewrite (HDISP _ EM); rewrite EM in GA; unfold M in GA;
  do 5 zs; br_true; do 7 zs;
  eapply HARM; [ eassumption | eapply ILOOP_intro; try reflexivity; exact HMEM | eassumption | eassumption | eassumption | eassumption | exact EM ].

Definition LPOST (X : ictx) (res : istop * iw) : machine_state -> Prop :=
  fun ms => (match fst res with SLeave => ILEAVE X (snd res) ms | SRet rc => IRET X rc (snd res) ms end)
            /\ WINV (snd res) /\ ATY (w_s (snd res)) /\ PATI X (snd res).

Definition lstep (w : iw) : iw + (istop * iw) :=
  match dispatch ivar_ref flush w with
  | ARun _ w' => inl w'
  | ALeave w' => inr (SLeave, w')
  | ARet rc w' => inr (SRet rc, w')
  end.

End Loop.
