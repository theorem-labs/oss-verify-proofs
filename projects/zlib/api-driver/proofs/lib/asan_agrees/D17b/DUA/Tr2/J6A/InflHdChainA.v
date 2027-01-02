(*            (shared C5               , rules               ):                                ,                 11-15 text                         (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*         (H3, inflate() on ASan,           ): harm_postA_chain, the twin of                              A header
   arm whose code stores into the record and the state and then falls into the next arm's code (COMMENT into HCRC, NAME
   into COMMENT, ...) composes its prefix (w -> w1, M -> M1, record g -> g1) with the next arm's harm_postA from w1.
   The prefix gives hrel g g1 (its buffers kept or cleared), hrepA6 at M1 and CLRSA hb g g1 M1 (a buffer it cleared still
   holds its bytes at M1); the next arm must not clear a buffer the prefix kept unless that buffer is the entry's
   (InflHdLoopA.CLRSA_step's premises). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate
  InflateInv InflateInvC GzHeader InflateHead InflatePHead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zi Require ZiHdKept.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require InflHdS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflLoop6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHdSA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHdFrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHdLoopA.
Import ListNotations.
Local Open Scope Z_scope.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section Ch.
  Variable v : icvA.
  Hypothesis C : ictxA v.

  Lemma harm_postA_chain : forall RNG w w1 hb g g1 M M1 res R' M' pc',
    hctxA v RNG hb g -> ZiHdKept.hrel g g1 -> hrepA6 M1 (ca_hd v) hb g1 ->
    0 <= ir_put (w_r w1) -> ir_put (w_r (fst (InflHdS.hres_w res))) <= ca_NO v ->
    same_blocksA (w_s w) (w_s w1) -> MFRAMEAH v hb g (ir_put (w_r w)) (ir_put (w_r w1)) M M1 -> CLRSA hb g g1 M1 ->
    harm_postA v w1 hb g1 M1 res R' M' pc' ->
    (gzh_extra g1 <> None -> gzh_extra (snd (InflHdS.hres_w res)) = None -> gzh_extra g1 = gzh_extra g) ->
    (gzh_name g1 <> None -> gzh_name (snd (InflHdS.hres_w res)) = None -> gzh_name g1 = gzh_name g) ->
    (gzh_comment g1 <> None -> gzh_comment (snd (InflHdS.hres_w res)) = None -> gzh_comment g1 = gzh_comment g) ->
    harm_postA v w hb g M res R' M' pc'.
  Proof using C.
    intros RNG w w1 hb g g1 M M1 res R' M' pc' HC K HR1 Q0 Q1 HS HF HCL HP Ex En Ec.
    pose proof (hfpA6_hrel M1 (ca_hd v) hb g g1 K HR1) as Hfp.
    destruct res as [u [w' g'] | [w' g'] | rc [w' g']]; cbn [harm_postA InflHdS.hres_w fst snd] in *.
    - destruct HP as (A & B & S2 & D & E & F & G).
      split; [exact A|]. split; [exact B|]. split; [exact (same_blocksA_trans _ _ _ HS S2)|].
      split; [exact (MFRAMEAH_trans v hb g g1 _ _ _ M M1 M' HF D Hfp)|].
      split; [exact E|]. split; [exact F|].
      exact (CLRSA_step v C RNG hb g g1 g' M1 M' _ _ HC K HR1 Q0 Q1 D HCL G Ex En Ec).
    - destruct HP as (A & B & D & E & F & G).
      split; [exact A|]. split; [exact (loop_postA_reanchor v w w1 _ _ _ _ HS B)|].
      split; [exact (MFRAMEAH_trans v hb g g1 _ _ _ M M1 M' HF D Hfp)|].
      split; [exact E|]. split; [exact F|].
      exact (CLRSA_step v C RNG hb g g1 g' M1 M' _ _ HC K HR1 Q0 Q1 D HCL G Ex En Ec).
    - destruct HP as (A & B & D & E & F & G).
      split; [exact A|]. split; [exact (loop_postA_reanchor v w w1 _ _ _ _ HS B)|].
      split; [exact (MFRAMEAH_trans v hb g g1 _ _ _ M M1 M' HF D Hfp)|].
      split; [exact E|]. split; [exact F|].
      exact (CLRSA_step v C RNG hb g g1 g' M1 M' _ _ HC K HR1 Q0 Q1 D HCL G Ex En Ec).
  Qed.
End Ch.
End FXG.
