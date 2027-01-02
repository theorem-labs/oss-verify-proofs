(*            (shared C5               , rules               ):                            ,                 11-15 text                     (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* unit-d            (ASan deflate() G6): the whole-call contract D6A/DeflApiF6a.deflate_run6agF from the chain.
   - [dparts_at]: what the chain takes at one call: G0's front with its premise, G0's epilogue, the fifteen stage
     cases with G6's premises and posts (D6A/DeflPreA), and AF6a's narrowing to FR = 0 at exit.
   - [deflate_run6agF_of]: deflate_run6agF at SAFEGA (D6A/DeflOblA) from dparts_at at every call and
     DEFL_FR6a <= K; the obligations are DeflOblA.okf_safeg's. NEW.
   r1 (unit-d       ): deflate_run6agF r1's three new premises (DeflApiF6a r1: fakeA and the two rwin) pass through
   to dparts_at. REPLACE on d0fca17d.
   r2 (unit-d): deflate_run6agF r3's stack-window shadow premise (DeflApiF6a r3) passes through to dparts_at. REPLACE
   on 19363c67.
   r3 (unit-d, G1,          ): deflate_run6agF r4's last post conjunct (fk_keep_out over ZRFo) from DeflChainA r4's
   deflate_postA. REPLACE on 8382209a.
   r4 (unit-d           , the final instance): the four stage cases whose walks dereference s->gzhead (EXTRA's body,
   NAME, COMMENT, HCRC) take [ds_gzhead ds <> 0] beside their group's premise (DeflOblA r1), so they hold at a call
   with gzhead = 0, where the chain never reaches them. deflate_run6agF does not change. REPLACE on a523f64f. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflBlkApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflKit6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflKitF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflBlkApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflStgA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflStgAX. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflChainA_M. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflChainA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflPreA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflOblA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflApiF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require FrameA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtFrameFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require TreesApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DeflPremA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.RunConst.runConstT}.

Section Parts.
Variable AHEAPa : ABase.alayout -> footprint -> AsanCtrl.astate -> list ABase.ablock -> (word -> option byte) -> Prop.
Variables (ROM : (word -> option byte) -> Prop) (K : Z) (CSAFE : deflate_state -> Z -> Prop).
Variables (RNG : footprint) (L : ABase.alayout) (st : AsanCtrl.astate) (LB : list ABase.ablock)
          (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state)
          (flush : Z) (ra : word) (sp : Z) (gzh : gz_header).
Local Abbreviation STMT := (dstg_stmtK ROM mem S p zp ds flush sp RNG K AHEAPa L st LB).
Local Abbreviation STMTX := (dstg_stmtAX ROM mem S p zp ds flush ra sp RNG K AHEAPa L st LB).
Local Abbreviation PT := (fun _ : deflate_state => True).
Local Abbreviation QT := (fun _ _ : deflate_state => True).

(** everything the chain takes at one call *)
Definition dparts_at : Prop :=
  exists FPRE : Prop, FPRE
  /\ dfront_stmtK ROM mem S p zp ds flush ra sp RNG K AHEAPa L st LB FPRE
  /\ depi_stmtK S p zp ds sp RNG K
  /\ STMT D_INIT (fun X => ds_status X = INIT_STATE /\ ds_wrap X = 0 /\ PT X) stg_init0 (fun _ => D_BLK) QT
  /\ STMT D_INIT (fun X => ds_status X = INIT_STATE /\ ds_wrap X <> 0 /\ P_INIT1A ds X) stg_init1 (fun _ => D_GZ) QT
  /\ STMT D_GZ (fun X => ds_status X <> GZIP_STATE /\ P_STA X) stg_id (fun _ => D_EX) QT
  /\ STMT D_GZ (fun X => ds_status X = GZIP_STATE /\ ds_gzhead X = 0 /\ P_GZNA ds X) (stg_gz gzh) (fun _ => D_EX) QT
  /\ STMT D_GZ (fun X => ds_status X = GZIP_STATE /\ ds_gzhead X <> 0 /\ P_GZRA ds X)
          (stg_gz gzh) (fun _ => D_EXB) (Q_HDRA ds)
  /\ STMT D_EX (fun X => ds_status X <> EXTRA_STATE /\ P_STA X) stg_id (fun _ => D_HT) QT
  /\ STMT D_EX (fun X => ds_status X = EXTRA_STATE /\ PT X) stg_id (fun _ => D_EXB) QT
  /\ STMT D_EXB (fun X => ds_status X = EXTRA_STATE /\ (P_EXA gzh ds X /\ ds_gzhead ds <> 0)) (stg_ex gzh)
          (fun _ => D_NAME) (Q_HDRA ds)
  /\ STMT D_HT (fun X => ds_status X <> EXTRA_STATE /\ P_STA X) stg_id nx_ht QT
  /\ STMT D_NAME (fun X => ds_status X = NAME_STATE /\ (P_NAMEA gzh ds X /\ ds_gzhead ds <> 0)) (stg_name gzh)
          (fun _ => D_COM) (Q_HDRA ds)
  /\ STMT D_COM (fun X => ds_status X = COMMENT_STATE /\ (P_COMA gzh ds X /\ ds_gzhead ds <> 0)) (stg_com gzh)
          (fun _ => D_HCRC) (Q_COMA ds)
  /\ STMT D_HCRC (fun X => ds_status X = HCRC_STATE /\ (P_HCRCA ds X /\ ds_gzhead ds <> 0)) (stg_hcrc gzh)
          (fun _ => D_BLK) QT
  (* r2: the block stages in DeflStgAX's form, the trailer at every anchor, the exit narrowing at the anchor *)
  /\ STMTX D_BLK (P_BLKA CSAFE ds flush) (stg_blkA flush) (fun _ => D_TRL) QT
  /\ STMTX D_BLKF (fun X => ds_status X = FINISH_STATE /\ cs_avail_in (ds_strm X) = 0 /\ P_BLKA CSAFE ds flush X)
          (stg_blkA flush) (fun _ => D_TRL) QT
  /\ (forall m0, DKHA ROM m0 S p zp ds flush ra sp K DEFL_FR6a ->
        dstg_stmtK ROM m0 S p zp ds flush sp RNG K AHEAPa L st LB D_TRL (P_TRLA ds flush) (stg_trl flush)
          (fun _ => D_TRL) QT)
  /\ (forall m0 m1 M X, anchorA ROM mem S p zp ds flush ra sp K L m0 ->
        agree_out ((sp - DEFL_FR6a, DEFL_FR6a) :: FrameA.fake_out L) mem m1 ->
        DeflKit6a.DI ROM m0 S p zp ds sp K DEFL_FR6a m1 M X -> AF6a S p zp ds sp K DEFL_FR6a M ->
        AF6a S p zp ds sp K 0 M).

End Parts.

(** the caller's kit (FR = 0) at deflate()'s frame view (       's DStA6a_Y.dkha_widenA, restated here so this file
    does not import deflate_stored's proof) *)
Lemma dkha_widenT : forall ROM mem S p zp ds flush ra sp K FR',
  DKHA ROM mem S p zp ds flush ra sp K 0 -> 0 <= FR' < K -> FR' mod 16 = 0 ->
  DKHA ROM mem S p zp ds flush ra sp K FR'.
Proof.
  intros ROM mem S p zp ds flush ra sp K FR' [[HL Hret Hzr Hfl Hwf Hrom Hroml HK] Haf (Hs16 & HK16 & _) Hfr Hhi] HF HF16.
  destruct Haf as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14 & A15).
  assert (HB : 0 <= sp - K) by (unfold HIGHMEM_LO in Hhi; lia).
  constructor.
  - constructor; try assumption. lia.
  - unfold AF6a. do 8 (split; [assumption|]). split.
    + unfold StackA.stk_shz0 in *. eapply DeflKitA6a.shz0_sub; [exact A9 | lia | lia | lia | lia].
    + repeat (split; [assumption|]). assumption.
  - repeat split; assumption.
  - lia.
  - exact Hhi.
Qed.

(** * The whole call *)
Theorem deflate_run6agF_of :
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
     SAFEGA CSAFE gzh ds flush ->
     getr regs 10 = zw (p_strm p) -> getr regs 11 = zw flush -> getr regs 2 = zw sp -> getr regs 1 = ra ->
     dparts_at AHEAPa ROM K CSAFE RNG L st LB mem S p zp ds flush ra sp gzh) ->
  deflate_run6agF AHEAPa ROM K (SAFEGA CSAFE).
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
           (fun X EF => okf_safeg CSAFE gzh ds flush X HSAFE EF)).
Qed.

End FXG.
