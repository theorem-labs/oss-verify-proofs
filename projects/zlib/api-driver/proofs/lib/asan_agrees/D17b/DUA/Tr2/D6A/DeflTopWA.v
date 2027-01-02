(*            (shared C5               , rules               ):                             ,                 11-15 text                      (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*              (W4b part c,           , DEV): deflate()'s whole-call contract at a precondition every call can meet.
   unit-d's chain (DeflTopA.deflate_run6agF_of) reads its precondition SAFEGA twice: the front's premise DFPRE (through
   DeflInstA.safega_liveI) and the stage obligations when the front goes on (DeflOblA.okf_safeg under
   `front_g f ds = (X, None)`). The front (DflA6a_7.dfront_okA) walks every early return itself.
   - [LIVEW]: the facts DFPRE reads, as safega_liveI gives them (output room included: the instance takes
     next_out <> NULL from lz_live, which only places a non-empty output range);
   - [SAFEW CSAFE gzh ds f]: LIVEW, and SAFEGA when the front goes on;
   - [deflate_run6agF_ofW]: DeflTopA.deflate_run6agF_of at SAFEW, the same proof with the obligation taken under the
     front's continuation. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel DSLayout ZSLayout FillWinMem RomRead TreesRod.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState Trees TreeModel DeflateLz DeflateBlk Deflate DeflateGz FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflBlkApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflKit6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflKitF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflBlkApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflStgA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflStgAX. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflChainA_M. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflChainA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflPreA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflOblA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflTopA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require FrameA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtFrameFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require TreesApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DeflPremA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DflA6a_2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6S Require Defl6_M_free.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(** the facts the front's premise reads (DeflInstA.safega_liveI's conclusion; output room, which the instance needs
    for next_out <> NULL through lz_live) *)
Definition LIVEW (ds : deflate_state) (f : Z) : Prop :=
  DflA6a_2.dstat_anyA (ds_status ds) /\ 0 < cs_avail_out (ds_strm ds) < 2 ^ 31
  /\ 0 <= cs_avail_in (ds_strm ds) < 2 ^ 31 /\ 0 <= ds_pending ds < 2 ^ 31 /\ cs_next_in (ds_strm ds) = 0
  /\ - 2 ^ 30 <= ds_last_flush ds < 2 ^ 30 /\ 0 <= arr_len (cs_input (ds_strm ds))
  /\ (ds_pending ds <> 0 ->
        Defl6_M_free.fp_pre6 (ds_lit_bufsize ds * 4) (set_last_flush ds f)
        /\ 0 <= cs_avail_out (ds_strm (flush_pending (set_last_flush ds f))) < 2 ^ 31
        /\ 0 <= ds_status (flush_pending (set_last_flush ds f)) < 2 ^ 31
        /\ cs_avail_in (ds_strm (flush_pending (set_last_flush ds f))) = cs_avail_in (ds_strm ds)).

(** deflate()'s precondition at any call: SAFEGA only when the front goes on *)
Definition SAFEW (CSAFE : deflate_state -> Z -> Prop) (gzh : gz_header) (ds : deflate_state) (f : Z) : Prop :=
  LIVEW ds f /\ (forall X, front_g f ds = (X, None) -> SAFEGA CSAFE gzh ds f).

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.RunConst.runConstT}.

(** * The whole call at SAFEW (DeflTopA.deflate_run6agF_of's proof) *)
Theorem deflate_run6agF_ofW :
  forall (AHEAPa : ABase.alayout -> footprint -> AsanCtrl.astate -> list ABase.ablock -> (word -> option byte) -> Prop)
         (ROM : (word -> option byte) -> Prop) (K : Z) (CSAFE : deflate_state -> Z -> Prop),
  DEFL_FR6a < K ->
  (forall (RNG : footprint) (L : ABase.alayout) (st : AsanCtrl.astate) (LB : list ABase.ablock)
          (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state)
          (flush : Z) (ra : word) (sp : Z) (regs : bvmap 5 word) (gzh : gz_header) (E N C : Z),
     BtFrameFk6a.stack_malloc_run6aPFk AHEAPa 1 -> FrameA.fake_release_a AHEAPa ->
     DKHA ROM mem S p zp ds flush ra sp K 0 -> DKF RNG K S sp p zp ds ->
     DPTRSA S p zp -> 0 < zp_in zp \/ cs_avail_in (ds_strm ds) = 0 ->
     zp_msg zp (MSG_ERR Z_STREAM_ERROR) = ZMSG_SE_A -> zp_msg zp (MSG_ERR Z_BUF_ERROR) = ZMSG_BE_A ->
     TreesApiF6a.trees_tab_shz mem -> DeflPremA.dcfg_okA mem -> ShadowWrA.stk_shw s6a_segs mem sp K ->
     AHEAPa L RNG st LB mem -> AFake_iface.afake_rng L RNG -> getr regs 4 = zw RTlsA.RATP_A ->
     RunConst.ATOP + 4096 + K <= sp -> sp <= ABase.al_top L ->
     lz_apart_fake L LB S p zp ds -> lz_live LB S p zp ds ->
     fakeA S p zp ds sp K L LB -> DeflKitA6a.rwin mem (p_head p) (2 * ds_hash_size ds) -> DeflKitA6a.rwin mem S dsl_SIZE ->
     rng RNG (ShadowA.shadow_of (sp - K)) (Z.of_nat (ShadowA.nshz (sp - K) K)) ->
     (ds_gzhead ds <> 0 -> gzx_cellsA mem (ds_gzhead ds) E N C gzh
                           /\ gzx_apartA S p zp ds sp K L (ds_gzhead ds) E N C gzh
                           /\ DeflPremA.gzx_shA mem RNG (ds_gzhead ds) E N C gzh) ->
     SAFEW CSAFE gzh ds flush ->
     getr regs 10 = zw (p_strm p) -> getr regs 11 = zw flush -> getr regs 2 = zw sp -> getr regs 1 = ra ->
     dparts_at AHEAPa ROM K CSAFE RNG L st LB mem S p zp ds flush ra sp gzh) ->
  deflate_run6agF AHEAPa ROM K (SAFEW CSAFE).
Proof.
  intros AHEAPa ROM K CSAFE KFR PARTS.
  unfold deflate_run6agF.
  intros RNG L st LB mem S p zp ds flush ra sp regs gzh E N C H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17
    H18 GF GR GS GW H19 HSAFE P10 P11 P2 P1.
  destruct (PARTS RNG L st LB mem S p zp ds flush ra sp regs gzh E N C H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14
              H15 H16 H17 H18 GF GR GS GW H19 HSAFE P10 P11 P2 P1)
    as (FPRE & HFP & FRONT & EPI & S1 & S2 & S3 & S4 & S5 & S6 & S7 & S8 & S9 & S10 & S11 & S12 & S13 & S14 & S15
        & AFN).
  assert (HA0 : DKHA ROM mem S p zp ds flush ra sp K DEFL_FR6a)
    by (apply dkha_widenT; [exact H3 | unfold DEFL_FR6a in *; lia | reflexivity]).
  exact (deflate_postA ROM mem S p zp ds flush ra sp RNG K gzh AHEAPa L st LB
           _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
           S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 S12 S13 S14 S15 FPRE FRONT EPI HA0 ltac:(lia) AFN regs P10 P11 P2 P1 H14 HFP
           (fun X EF => okf_safeg CSAFE gzh ds flush X (proj2 HSAFE X EF) EF)).
Qed.

End FXG.
