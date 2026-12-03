(*                      AU PORT (                  , owner          ; helper           on            's rows       ,
                          row D6A/DeflChainA MINE): D17b/DUAU/Tr2/D6A/DeflChainA.v from the 11-15 Both text
   D17b/Both/D6A/DeflChainA.v (             , unreplayed; its md5 in port_r4's line below) by the Both route, bundle
                              port_r4 +             (module paths and short qualifiers only), retarget_r5 +             (no
   change). Statements as the 11-15 text.
   ZLIB: deflate() is named by its entry AddrAU.f_deflate in the run statements it chains (relabel_au         5 REVIEW-ZLIB
   lines). The Both route keeps them: AU r2 deflate is EQUAL up to addresses to the 11-15 Both build's (         's zclib/dis2
   compare;          's                         ), so the stage entries carry over; no instruction is stepped here.
   CHANGES after the port: PROOF-USING PINS (the lead's rule,            's relay) on its 21 Section lemmas, each list the one
   `Set Suggest Proof Using` printed for the unpinned port (closed arity unchanged; kernel compare against the unpinned port).
   DECIMALS: decscan r17 (sentence-end literals, shadow sums, image bounds): 0 hits; no disassembly line in the comments.
   QUALIFIERS: every D17b constant of its closed statements resolves to the AU tree D17b.DUAU (Printing Fully Qualified      ).
   Inputs (published):          's D6A/DeflBlkApiF6a,          's D6A/DeflStgA / DeflChainA_M / DeflFinA, my D6A/DeflStgAX.
   No stubs. Symbol plus offset only. *)
(*            (shared C5               , rules                ):                               ,                 11-15 text                            (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* unit-d            (ASan deflate() G6,          ): the chain of deflate()'s stage statements (       's D6A/DeflStgA)
   into the whole call, every level / strategy / flush / wrap / gzhead, against DeflateGz.deflate_core_g
   (D6A/DeflChainA_M's stage functions and results).
   - [dstg_stmtK] / [AFDK]: DeflStgA r1's statement and frame facts at one call (r1 as drafted for          gp / tp
     kept, the heap AHEAPa in the frame facts, the memory DI is relative to moving inside the fake frame, a post slot,
     and the entry D_EXB); [dfront_stmtK] / [depi_stmtK]: G0's front and epilogue.
   - Section Chain: the fifteen stage cases as hypotheses, each with its group's premise P_* and post Q_*;
     [TOEPI g X r] (from entry g at X to the epilogue with the result r); [ok_*]: each P_* at every state the model
     reaches, given the posts on the way; [toepi_*] per entry; [deflate_chainA]: the call, from deflate()'s first
     instruction to ra, in DI form. NEW.
   r2 (               /        /       , unit-d       ): depi_stmtK takes ret_ok of the saved ra; the block stages are
   D6A/DeflStgAX's (tp at entry, a new anchor m0 after the lz call, at stg_blkA); TOEPI and the chain carry the anchor
   (anchorA) and tp; the trailer stage holds at every anchor.
   r3 (unit-d           , DeflStgA r2 / DeflStgAX r1's item (f)): the stages' new keep conjunct is read past.
   r4 (unit-d, G1,          ): that keep conjunct is threaded: TOEPI and deflate_chainA carry
   FrameA.fk_keep_out [(SP, DEFL_FR6a)] LB (the front's agree_out gives it), and deflate_postA gives
   FrameA.fk_keep_out over ZRFo (DI's agreement lies inside ZRFo), deflate_run6agF r4's last conjunct.
   REPLACE on 6f26703e. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib BuildTreeLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate DeflateGz LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflBlkApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKit6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrSmallApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflBlkApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflStgA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflStgAX. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflChainA_M. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflFinA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameA.
Import ListNotations.
Local Open Scope Z_scope.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* the registers deflate()'s prologue saves and its epilogue restores (FRMSD) *)
Definition SAVEDA : list reg := [1; 8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv.

(** r4: a keep composes; an agreement keeps *)
Lemma fk_keep_transA : forall W LB (m a b : word -> option byte), FrameA.fk_keep_out W LB m a ->
  FrameA.fk_keep_out W LB a b -> FrameA.fk_keep_out W LB m b.
Proof using. intros W LB m a b K1 K2 x Hx HW HB. rewrite (K2 x Hx HW HB). exact (K1 x Hx HW HB). Qed.

Lemma fk_of_agreeA : forall W LB (m m' : word -> option byte), agree_out W m m' -> FrameA.fk_keep_out W LB m m'.
Proof using.
  intros W LB m m' A x Hx HW _. apply A.
  change (Z_to_bv 64 x) with (zw x). rewrite u_zw_small by exact Hx. exact HW.
Qed.

Section Stmt.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word)
          (sp : Z) (RNG : footprint) (K : Z).
Variable AHEAPa : ABase.alayout -> footprint -> AsanCtrl.astate -> list ABase.ablock -> (word -> option byte) -> Prop.
Variables (L : ABase.alayout) (st : AsanCtrl.astate) (LB : list ABase.ablock).
Local Abbreviation strm := (p_strm p).
Local Abbreviation SP := (sp - DEFL_FR6a).
Local Abbreviation DI := (DeflKit6a.DI ROM mem S p zp ds sp K DEFL_FR6a).
Local Abbreviation AF := (AF6a S p zp ds sp K DEFL_FR6a).
Local Abbreviation FRMS := (FRMSD sp).
Local Abbreviation DREG := (dregA S p flush sp).
Local Abbreviation HEAP := (AHEAPa L RNG st LB).

(** DeflStgA r1's frame facts (with the heap) and stage statement, at this call *)
Definition AFDK (g : dstgA) (m : word -> option byte) (regs0 : bvmap 5 word) : Prop :=
  AFD S p zp ds flush sp RNG K AHEAPa L st LB g m regs0.

Definition dstg_stmtK (g : dstgA) (pre : deflate_state -> Prop) (stg : deflate_state -> deflate_state * option Z)
    (next : deflate_state -> dstgA) (post : deflate_state -> deflate_state -> Prop) : Prop :=
  dstg_stmtA ROM mem S p zp ds flush sp RNG K AHEAPa L st LB g pre stg next post.

(** G0's front: from deflate()'s first instruction to the front's exit (D6A/DeflChainA_M.front_g, nx_front), DI over
    the memory m1 after the prologue (which differs from the call's only in the 352-byte frame) *)
Definition dfront_stmtK (FPRE : Prop) : Prop :=
  forall regs, getr regs 10 = zw strm -> getr regs 11 = zw flush -> getr regs 2 = zw sp -> getr regs 1 = ra -> FPRE ->
  exists R M m1,
    mstepsF s6a_segs RNG (mkst regs ((waddr! AddrAU.f_deflate) : word) mem s6a_rom)
      (mkst R (match snd (front_g flush ds) with
               | None => dstg_pc (nx_front (fst (front_g flush ds)))
               | Some _ => pc_epiA end) M s6a_rom)
    /\ agree_out [(SP, DEFL_FR6a)] mem m1
    /\ DI m1 M (fst (front_g flush ds))
    /\ getr R 3 = getr regs 3 /\ getr R 4 = getr regs 4
    /\ match snd (front_g flush ds) with
       | None => AFDK (nx_front (fst (front_g flush ds))) M regs
                 /\ DREG (nx_front (fst (front_g flush ds))) (fst (front_g flush ds)) R
       | Some rc => AF M /\ FRMS M regs /\ HEAP M /\ getr R 2 = zw SP /\ getr R 10 = zw rc
       end.

(** G0's epilogue: the saved registers back, sp back, return to the saved ra; memory and a0 unchanged *)
Definition depi_stmtK : Prop :=
  forall R (regs0 : bvmap 5 word) M, AF M -> FRMS M regs0 -> getr R 2 = zw SP -> ret_ok (getr regs0 1) ->
  exists R',
    mstepsF s6a_segs RNG (mkst R pc_epiA M s6a_rom) (mkst R' (getr regs0 1) M s6a_rom)
    /\ getr R' 2 = zw sp
    /\ (forall r : reg, reg_in r SAVEDA = true -> getr R' r = getr regs0 r)
    /\ (forall r : reg, reg_in r (2%bv :: SAVEDA) = false -> getr R' r = getr R r).

(** from entry g at X to the epilogue with the result r; r2: at the anchor mem (DKHA there, tp at entry), handing on
    the anchor m0 the epilogue's memory is DI-related to *)
Definition TOEPI (g : dstgA) (X : deflate_state) (r : deflate_state * Z) : Prop :=
  DKHA ROM mem S p zp ds flush ra sp K DEFL_FR6a ->
  forall regs (regs0 : bvmap 5 word) m1 m,
    getr regs 4 = zw RTlsA.RATP_A ->
    DI m1 m X -> AFDK g m regs0 -> DREG g X regs ->
    exists R M m1' m0,
      mstepsF s6a_segs RNG (mkst regs (dstg_pc g) m s6a_rom) (mkst R pc_epiA M s6a_rom)
      /\ agree_out ((SP, DEFL_FR6a) :: FrameA.fake_out L) m1 m1'
      /\ anchorA ROM mem S p zp ds flush ra sp K L m0 /\ DeflKit6a.DI ROM m0 S p zp ds sp K DEFL_FR6a m1' M (fst r)
      /\ AF M /\ FRMS M regs0 /\ HEAP M /\ getr R 2 = zw SP /\ getr R 10 = zw (snd r)
      /\ getr R 3 = getr regs 3 /\ getr R 4 = getr regs 4
      (* r4: the live blocks and live fake frames keep their bytes outside deflate()'s frame *)
      /\ FrameA.fk_keep_out [(SP, DEFL_FR6a)] LB m1 m1'.

Lemma anchorA_refl : DKHA ROM mem S p zp ds flush ra sp K DEFL_FR6a -> anchorA ROM mem S p zp ds flush ra sp K L mem.
Proof using. intros HA. split; [apply agree_out_refl | split; [intros x Hx; exact Hx | exact HA]]. Qed.

(** one stage, then the rest *)
Lemma toepi_step : forall g pre stg next post X k,
  dstg_stmtK g pre stg next post -> pre X ->
  (forall X', stg X = (X', None) -> post X X' -> TOEPI (next X') X' (k X')) ->
  TOEPI g X (ret_k (stg X) k).
Proof using.
  intros g pre stg next post X k H Hpre Hk HA regs regs0 m1 m T4 HDI HAF HREG.
  destruct (H regs regs0 m1 m X HDI HAF HREG Hpre) as (R & M & m1' & Hms & Hag & HFK & HDI' & K3 & K4 & Hpost).
  destruct (stg X) as [X' [rc|]] eqn:E; cbn [fst snd ret_k] in *.
  - destruct Hpost as (HAF' & HFR & HHP & A2 & A10).
    exists R, M, m1', mem.
    exact (conj Hms (conj Hag (conj (anchorA_refl HA) (conj HDI' (conj HAF' (conj HFR (conj HHP (conj A2
             (conj A10 (conj K3 (conj K4 HFK))))))))))).
  - destruct Hpost as (HAF' & HREG' & HQ).
    destruct (Hk X' eq_refl HQ HA R regs0 m1' M ltac:(rewrite K4; exact T4) HDI' HAF' HREG')
      as (R2 & M2 & m1'' & m0 & Hms2 & Hag2 & Han & HDI2 & HAF2 & HFR2 & HHP2 & A2 & A10 & K3' & K4' & HFK2).
    exists R2, M2, m1'', m0. split; [eapply mstepsF_trans; [exact Hms | exact Hms2]|].
    split; [eapply agree_out_trans; [exact Hag | exact Hag2]|].
    refine (conj Han (conj HDI2 (conj HAF2 (conj HFR2 (conj HHP2 (conj A2 (conj A10 (conj _ (conj _ _)))))))));
      [rewrite K3'; exact K3 | rewrite K4'; exact K4 | exact (fk_keep_transA _ _ _ _ _ HFK HFK2)].
Qed.

End Stmt.

(** anchors compose *)
Lemma anchorA_trans : forall ROM mem m0 m0' S p zp ds flush ra sp K L,
  anchorA ROM mem S p zp ds flush ra sp K L m0 -> anchorA ROM m0 S p zp ds flush ra sp K L m0' ->
  anchorA ROM mem S p zp ds flush ra sp K L m0'.
Proof using.
  intros ROM mem m0 m0' S p zp ds flush ra sp K L (A1 & G1 & _) (A2 & G2 & H2).
  split; [eapply agree_out_trans; [exact A1 | exact A2]|]. split; [intros x Hx; exact (G2 x (G1 x Hx)) | exact H2].
Qed.

(** a block stage (DeflStgAX: tp, a new anchor), then the rest at that anchor *)
Lemma toepi_stepX : forall ROM mem S p zp ds flush ra sp RNG K AHEAPa L st LB g pre stg next post X k,
  dstg_stmtAX ROM mem S p zp ds flush ra sp RNG K AHEAPa L st LB g pre stg next post -> pre X ->
  (forall X' m0, stg X = (X', None) -> post X X' -> anchorA ROM mem S p zp ds flush ra sp K L m0 ->
     TOEPI ROM m0 S p zp ds flush ra sp RNG K AHEAPa L st LB (next X') X' (k X')) ->
  TOEPI ROM mem S p zp ds flush ra sp RNG K AHEAPa L st LB g X (ret_k (stg X) k).
Proof using.
  intros ROM mem S p zp ds flush ra sp RNG K AHEAPa L st LB g pre stg next post X k H Hpre Hk HA regs regs0 m1 m T4
    HDI HAF HREG.
  destruct (H regs regs0 m1 m X T4 HDI HAF HREG Hpre)
    as (R & M & m1' & m0 & Hms & Hag & HFK & Han & HDI' & K3 & K4 & Hpost).
  destruct (stg X) as [X' [rc|]] eqn:E; cbn [fst snd ret_k] in *.
  - destruct Hpost as (HAF' & HFR & HHP & A2 & A10).
    exists R, M, m1', m0.
    exact (conj Hms (conj Hag (conj Han (conj HDI' (conj HAF' (conj HFR (conj HHP (conj A2
             (conj A10 (conj K3 (conj K4 HFK))))))))))).
  - destruct Hpost as (HAF' & HREG' & HQ).
    pose proof Han as (_ & _ & HA0).
    destruct (Hk X' m0 eq_refl HQ Han HA0 R regs0 m1' M ltac:(rewrite K4; exact T4) HDI' HAF' HREG')
      as (R2 & M2 & m1'' & m0' & Hms2 & Hag2 & Han2 & HDI2 & HAF2 & HFR2 & HHP2 & A2 & A10 & K3' & K4' & HFK2).
    exists R2, M2, m1'', m0'. split; [eapply mstepsF_trans; [exact Hms | exact Hms2]|].
    split; [eapply agree_out_trans; [exact Hag | exact Hag2]|].
    refine (conj (anchorA_trans _ _ _ _ _ _ _ _ _ _ _ _ _ Han Han2)
              (conj HDI2 (conj HAF2 (conj HFR2 (conj HHP2 (conj A2 (conj A10 (conj _ (conj _ _)))))))));
      [rewrite K3'; exact K3 | rewrite K4'; exact K4 | exact (fk_keep_transA _ _ _ _ _ HFK HFK2)].
Qed.

(** the register file at ra: the saved registers from the frame, sp, and gp / tp kept by the stages *)
Lemma reg_finA : forall (R' R regs : bvmap 5 word),
  getr R' 2 = getr regs 2 ->
  (forall r : reg, reg_in r SAVEDA = true -> getr R' r = getr regs r) ->
  (forall r : reg, reg_in r (2%bv :: SAVEDA) = false -> getr R' r = getr R r) ->
  getr R 3 = getr regs 3 -> getr R 4 = getr regs 4 ->
  forall r : reg, reg_in r LZ_CLOB = false -> getr R' r = getr regs r.
Proof using.
  intros R' R regs H2 Hs Hn K3 K4 r Hr.
  pose proof (CalleeKits6_free.reg_enum r) as E. unfold CalleeKits6_free.all_regs in E. cbn [In] in E.
  repeat (destruct E as [<-|E];
    [lazymatch goal with |- getr _ ?c = _ =>
       first [ discriminate Hr
             | exact H2
             | exact (Hs c eq_refl)
             | rewrite (Hn c eq_refl); first [exact K3 | exact K4 | solve [unfold getr; cbn; reflexivity]] ] end |]).
  destruct E.
Qed.

Section Chain.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word)
          (sp : Z) (RNG : footprint) (K : Z) (gzh : gz_header).
Variable AHEAPa : ABase.alayout -> footprint -> AsanCtrl.astate -> list ABase.ablock -> (word -> option byte) -> Prop.
Variables (L : ABase.alayout) (st : AsanCtrl.astate) (LB : list ABase.ablock).
Local Abbreviation strm := (p_strm p).
Local Abbreviation SP := (sp - DEFL_FR6a).
Local Abbreviation DI := (DeflKit6a.DI ROM mem S p zp ds sp K DEFL_FR6a).
Local Abbreviation AF := (AF6a S p zp ds sp K DEFL_FR6a).
Local Abbreviation STMT := (dstg_stmtK ROM mem S p zp ds flush sp RNG K AHEAPa L st LB).
Local Abbreviation STMTX := (dstg_stmtAX ROM mem S p zp ds flush ra sp RNG K AHEAPa L st LB).
Local Abbreviation TOE := (TOEPI ROM mem S p zp ds flush ra sp RNG K AHEAPa L st LB).
Local Abbreviation TOEat := (fun m0 => TOEPI ROM m0 S p zp ds flush ra sp RNG K AHEAPa L st LB).
Local Abbreviation ANC := (anchorA ROM mem S p zp ds flush ra sp K L).
Local Abbreviation RES := (res_at gzh flush).

(** * The stage cases (D6A/DeflChainA_M), each with its group's premise P_ and post Q_ *)
Variables (P_INIT0 P_INIT1 P_GZ0 P_GZN P_GZR P_EX0 P_EXT P_EXB P_HT P_NAME P_COM P_HCRC P_BLK P_BLKF P_TRL
           : deflate_state -> Prop).
Variables (Q_INIT0 Q_INIT1 Q_GZ0 Q_GZN Q_GZR Q_EX0 Q_EXT Q_EXB Q_HT Q_NAME Q_COM Q_HCRC Q_BLK Q_BLKF Q_TRL
           : deflate_state -> deflate_state -> Prop).
Hypothesis ST_INIT0 : STMT D_INIT (fun X => ds_status X = INIT_STATE /\ ds_wrap X = 0 /\ P_INIT0 X)
                        stg_init0 (fun _ => D_BLK) Q_INIT0.
Hypothesis ST_INIT1 : STMT D_INIT (fun X => ds_status X = INIT_STATE /\ ds_wrap X <> 0 /\ P_INIT1 X)
                        stg_init1 (fun _ => D_GZ) Q_INIT1.
Hypothesis ST_GZ0 : STMT D_GZ (fun X => ds_status X <> GZIP_STATE /\ P_GZ0 X) stg_id (fun _ => D_EX) Q_GZ0.
Hypothesis ST_GZN : STMT D_GZ (fun X => ds_status X = GZIP_STATE /\ ds_gzhead X = 0 /\ P_GZN X)
                      (stg_gz gzh) (fun _ => D_EX) Q_GZN.
Hypothesis ST_GZR : STMT D_GZ (fun X => ds_status X = GZIP_STATE /\ ds_gzhead X <> 0 /\ P_GZR X)
                      (stg_gz gzh) (fun _ => D_EXB) Q_GZR.
Hypothesis ST_EX0 : STMT D_EX (fun X => ds_status X <> EXTRA_STATE /\ P_EX0 X) stg_id (fun _ => D_HT) Q_EX0.
Hypothesis ST_EXT : STMT D_EX (fun X => ds_status X = EXTRA_STATE /\ P_EXT X) stg_id (fun _ => D_EXB) Q_EXT.
Hypothesis ST_EXB : STMT D_EXB (fun X => ds_status X = EXTRA_STATE /\ P_EXB X) (stg_ex gzh) (fun _ => D_NAME) Q_EXB.
Hypothesis ST_HT : STMT D_HT (fun X => ds_status X <> EXTRA_STATE /\ P_HT X) stg_id nx_ht Q_HT.
Hypothesis ST_NAME : STMT D_NAME (fun X => ds_status X = NAME_STATE /\ P_NAME X) (stg_name gzh) (fun _ => D_COM) Q_NAME.
Hypothesis ST_COM : STMT D_COM (fun X => ds_status X = COMMENT_STATE /\ P_COM X) (stg_com gzh) (fun _ => D_HCRC) Q_COM.
Hypothesis ST_HCRC : STMT D_HCRC (fun X => ds_status X = HCRC_STATE /\ P_HCRC X) (stg_hcrc gzh) (fun _ => D_BLK) Q_HCRC.
(* r2: the block stages hand on a new anchor (DeflStgAX); the trailer holds at every anchor *)
Hypothesis ST_BLK : STMTX D_BLK P_BLK (stg_blkA flush) (fun _ => D_TRL) Q_BLK.
Hypothesis ST_BLKF : STMTX D_BLKF (fun X => ds_status X = FINISH_STATE /\ cs_avail_in (ds_strm X) = 0 /\ P_BLKF X)
                       (stg_blkA flush) (fun _ => D_TRL) Q_BLKF.
Hypothesis ST_TRL : forall m0, DKHA ROM m0 S p zp ds flush ra sp K DEFL_FR6a ->
  dstg_stmtK ROM m0 S p zp ds flush sp RNG K AHEAPa L st LB D_TRL P_TRL (stg_trl flush) (fun _ => D_TRL) Q_TRL.

(** * Each P_ at every state the model reaches from an entry, given the posts on the way *)
Definition ok_trl (X : deflate_state) : Prop := P_TRL X.
Definition ok_blk (X : deflate_state) : Prop :=
  P_BLK X /\ (forall X', stg_blkA flush X = (X', None) -> Q_BLK X X' -> ok_trl X').
Definition ok_blkf (X : deflate_state) : Prop :=
  P_BLKF X /\ (forall X', stg_blkA flush X = (X', None) -> Q_BLKF X X' -> ok_trl X').
Definition ok_hcrc (X : deflate_state) : Prop :=
  P_HCRC X /\ (forall X', stg_hcrc gzh X = (X', None) -> Q_HCRC X X' -> ok_blk X').
Definition ok_com (X : deflate_state) : Prop :=
  P_COM X /\ (forall X', stg_com gzh X = (X', None) -> Q_COM X X' -> ok_hcrc X').
Definition ok_name (X : deflate_state) : Prop :=
  P_NAME X /\ (forall X', stg_name gzh X = (X', None) -> Q_NAME X X' -> ok_com X').
Definition ok_ht (X : deflate_state) : Prop :=
  P_HT X /\ (Q_HT X X ->
             match nx_ht X with D_HCRC => ok_hcrc X | D_COM => ok_com X | D_NAME => ok_name X | _ => ok_blk X end).
Definition ok_exb (X : deflate_state) : Prop :=
  P_EXB X /\ (forall X', stg_ex gzh X = (X', None) -> Q_EXB X X' -> ok_name X').
Definition ok_ex (X : deflate_state) : Prop :=
  if ds_status X =? EXTRA_STATE then P_EXT X /\ (Q_EXT X X -> ok_exb X)
  else P_EX0 X /\ (Q_EX0 X X -> ok_ht X).
Definition ok_gz (X : deflate_state) : Prop :=
  if ds_status X =? GZIP_STATE then
    if ds_gzhead X =? 0
    then P_GZN X /\ (forall X', stg_gz gzh X = (X', None) -> Q_GZN X X' -> ok_ex X')
    else P_GZR X /\ (forall X', stg_gz gzh X = (X', None) -> Q_GZR X X' -> ok_exb X')
  else P_GZ0 X /\ (Q_GZ0 X X -> ok_ex X).
Definition ok_init (X : deflate_state) : Prop :=
  if ds_wrap X =? 0 then P_INIT0 X /\ (Q_INIT0 X (set_status X BUSY_STATE) -> ok_blk (set_status X BUSY_STATE))
  else P_INIT1 X /\ (forall X', stg_init1 X = (X', None) -> Q_INIT1 X X' -> ok_gz X').
Definition ok_front (X : deflate_state) : Prop :=
  match nx_front X with D_INIT => ok_init X | D_BLKF => ok_blkf X | _ => ok_gz X end.

(** * Entry by entry, backwards *)
Local Ltac step_with ST := eapply toepi_step; [exact ST | |].

Lemma toepi_trl : forall m0 X, ok_trl X -> TOEat m0 D_TRL X (RES D_TRL X).
Proof using ST_TRL.
  intros m0 X H HA0. rewrite trl_res.
  refine (toepi_step ROM m0 S p zp ds flush ra sp RNG K AHEAPa L st LB D_TRL _ (stg_trl flush) (fun _ => D_TRL) _ X _
            (ST_TRL m0 HA0) H _ HA0).
  intros X' E. exfalso. unfold stg_trl in E. destruct (res_trl flush X). discriminate E.
Qed.

Lemma toepi_blk : forall X, ok_blk X -> TOE D_BLK X (RES D_BLK X).
Proof using ST_BLK ST_TRL.
  intros X [H Hn]. rewrite blk_res. eapply toepi_stepX; [exact ST_BLK | exact H |].
  intros X' m0 E Q _. exact (toepi_trl m0 X' (Hn X' E Q)).
Qed.

Lemma toepi_blkf : forall X, ds_status X = FINISH_STATE -> cs_avail_in (ds_strm X) = 0 -> ok_blkf X ->
  TOE D_BLKF X (RES D_BLKF X).
Proof using ST_BLKF ST_TRL.
  intros X E6 A0 [H Hn]. rewrite blkf_res. eapply toepi_stepX; [exact ST_BLKF | exact (conj E6 (conj A0 H)) |].
  intros X' m0 E Q _. exact (toepi_trl m0 X' (Hn X' E Q)).
Qed.

Lemma toepi_hcrc : forall X, ds_status X = HCRC_STATE -> ok_hcrc X -> TOE D_HCRC X (RES D_HCRC X).
Proof using ST_BLK ST_HCRC ST_TRL.
  intros X Es [H Hn]. rewrite hcrc_res. step_with ST_HCRC; [exact (conj Es H)|].
  intros X' E Q. exact (toepi_blk X' (Hn X' E Q)).
Qed.

Lemma toepi_com : forall X, ds_status X = COMMENT_STATE -> ok_com X -> TOE D_COM X (RES D_COM X).
Proof using ST_BLK ST_COM ST_HCRC ST_TRL.
  intros X Es [H Hn]. rewrite com_res. step_with ST_COM; [exact (conj Es H)|].
  intros X' E Q. exact (toepi_hcrc X' (st_com gzh X X' E Es) (Hn X' E Q)).
Qed.

Lemma toepi_name : forall X, ds_status X = NAME_STATE -> ok_name X -> TOE D_NAME X (RES D_NAME X).
Proof using ST_BLK ST_COM ST_HCRC ST_NAME ST_TRL.
  intros X Es [H Hn]. rewrite name_res. step_with ST_NAME; [exact (conj Es H)|].
  intros X' E Q. exact (toepi_com X' (st_name gzh X X' E Es) (Hn X' E Q)).
Qed.

Lemma toepi_ht : forall X, ds_status X <> EXTRA_STATE -> ok_ht X -> TOE D_HT X (RES D_HT X).
Proof using ST_BLK ST_COM ST_HCRC ST_HT ST_NAME ST_TRL.
  intros X Es [H Hn]. rewrite ht_res. step_with ST_HT; [exact (conj Es H)|].
  intros X' E Q. injection E as <-. specialize (Hn Q). revert Hn. unfold nx_ht.
  destruct (Z.eqb_spec (ds_status X) HCRC_STATE) as [E1|N1]; [exact (toepi_hcrc X E1)|].
  destruct (Z.eqb_spec (ds_status X) COMMENT_STATE) as [E2|N2]; [exact (toepi_com X E2)|].
  destruct (Z.eqb_spec (ds_status X) NAME_STATE) as [E3|N3]; [exact (toepi_name X E3) | exact (toepi_blk X)].
Qed.

Lemma toepi_exb : forall X, ds_status X = EXTRA_STATE -> ok_exb X -> TOE D_EXB X (RES D_EXB X).
Proof using ST_BLK ST_COM ST_EXB ST_HCRC ST_NAME ST_TRL.
  intros X Es [H Hn]. rewrite exb_res. step_with ST_EXB; [exact (conj Es H)|].
  intros X' E Q. exact (toepi_name X' (st_ex gzh X X' E Es) (Hn X' E Q)).
Qed.

Lemma toepi_ex : forall X, ok_ex X -> TOE D_EX X (RES D_EX X).
Proof using ST_BLK ST_COM ST_EX0 ST_EXB ST_EXT ST_HCRC ST_HT ST_NAME ST_TRL.
  intros X. unfold ok_ex. destruct (Z.eqb_spec (ds_status X) EXTRA_STATE) as [Es|Ns].
  - intros [H Hn]. rewrite ext_res. step_with ST_EXT; [exact (conj Es H)|].
    intros X' E Q. injection E as <-. exact (toepi_exb X Es (Hn Q)).
  - intros [H Hn]. rewrite (ex0_res gzh flush X Ns). step_with ST_EX0; [exact (conj Ns H)|].
    intros X' E Q. injection E as <-. exact (toepi_ht X Ns (Hn Q)).
Qed.

Lemma toepi_gz : forall X, ok_gz X -> TOE D_GZ X (RES D_GZ X).
Proof using ST_BLK ST_COM ST_EX0 ST_EXB ST_EXT ST_GZ0 ST_GZN ST_GZR ST_HCRC ST_HT ST_NAME ST_TRL.
  intros X. unfold ok_gz. destruct (Z.eqb_spec (ds_status X) GZIP_STATE) as [Es|Ns].
  - destruct (Z.eqb_spec (ds_gzhead X) 0) as [G0|G0].
    + intros [H Hn]. rewrite (gz_res gzh flush X Es). step_with ST_GZN; [exact (conj Es (conj G0 H))|].
      intros X' E Q. exact (toepi_ex X' (Hn X' E Q)).
    + intros [H Hn]. rewrite (gzr_res gzh flush X Es). step_with ST_GZR; [exact (conj Es (conj G0 H))|].
      intros X' E Q. exact (toepi_exb X' (st_gzr gzh X X' E G0) (Hn X' E Q)).
  - intros [H Hn]. rewrite (gz0_res gzh flush X Ns). step_with ST_GZ0; [exact (conj Ns H)|].
    intros X' E Q. injection E as <-. exact (toepi_ex X (Hn Q)).
Qed.

Lemma toepi_init : forall X, ds_status X = INIT_STATE -> ok_init X -> TOE D_INIT X (RES D_INIT X).
Proof using ST_BLK ST_COM ST_EX0 ST_EXB ST_EXT ST_GZ0 ST_GZN ST_GZR ST_HCRC ST_HT ST_INIT0 ST_INIT1 ST_NAME ST_TRL.
  intros X Es. unfold ok_init. destruct (Z.eqb_spec (ds_wrap X) 0) as [W0|W0].
  - intros [H Hn]. rewrite (init0_res gzh flush X Es W0). step_with ST_INIT0; [exact (conj Es (conj W0 H))|].
    intros X' E Q. injection E as <-. exact (toepi_blk _ (Hn Q)).
  - intros [H Hn]. rewrite (init1_res gzh flush X Es W0). step_with ST_INIT1; [exact (conj Es (conj W0 H))|].
    intros X' E Q. exact (toepi_gz X' (Hn X' E Q)).
Qed.

Lemma toepi_front : forall X, front_g flush ds = (X, None) -> ok_front X -> TOE (nx_front X) X (RES (nx_front X) X).
Proof using ST_BLK ST_BLKF ST_COM ST_EX0 ST_EXB ST_EXT ST_GZ0 ST_GZN ST_GZR ST_HCRC ST_HT ST_INIT0 ST_INIT1 ST_NAME ST_TRL.
  intros X EF. unfold ok_front, nx_front.
  destruct (Z.eqb_spec (ds_status X) INIT_STATE) as [E42|N42]; [exact (toepi_init X E42)|].
  destruct (Z.eqb_spec (ds_status X) FINISH_STATE) as [E6|N6]; [|exact (toepi_gz X)].
  exact (toepi_blkf X E6 (front_g_fin flush ds X EF E6)).
Qed.

(** * The call: from deflate()'s first instruction to ra, the result in DI form over the memory after the prologue,
    moved inside the fake frame *)
Variable FPRE : Prop.
Hypothesis FRONT : dfront_stmtK ROM mem S p zp ds flush ra sp RNG K AHEAPa L st LB FPRE.
Hypothesis EPI : depi_stmtK S p zp ds sp RNG K.
(* r2: the kit at the call's frame view (the anchor of every stage up to the block stage) *)
Hypothesis HA0 : DKHA ROM mem S p zp ds flush ra sp K DEFL_FR6a.

Theorem deflate_chainA : forall regs,
  getr regs 10 = zw strm -> getr regs 11 = zw flush -> getr regs 2 = zw sp -> getr regs 1 = ra ->
  getr regs 4 = zw RTlsA.RATP_A -> FPRE ->
  (forall X, front_g flush ds = (X, None) -> ok_front X) ->
  exists R M m1 m0,
    mstepsF s6a_segs RNG (mkst regs ((waddr! AddrAU.f_deflate) : word) mem s6a_rom) (mkst R ra M s6a_rom)
    /\ agree_out ((SP, DEFL_FR6a) :: FrameA.fake_out L) mem m1
    /\ ANC m0 /\ DeflKit6a.DI ROM m0 S p zp ds sp K DEFL_FR6a m1 M (fst (deflate_core_g gzh ds flush))
    /\ AF M /\ AHEAPa L RNG st LB M
    /\ getr R 10 = zw (snd (deflate_core_g gzh ds flush))
    /\ getr R 2 = zw sp
    /\ (forall r : reg, reg_in r LZ_CLOB = false -> getr R r = getr regs r)
    /\ getr R 1 = ra
    /\ FrameA.fk_keep_out [(SP, DEFL_FR6a)] LB mem m1.
Proof using EPI FRONT HA0 ST_BLK ST_BLKF ST_COM ST_EX0 ST_EXB ST_EXT ST_GZ0 ST_GZN ST_GZR ST_HCRC ST_HT ST_INIT0 ST_INIT1 ST_NAME ST_TRL.
  intros regs P10 P11 P2 P1 P4 HFP HOK.
  pose proof (dsh_ret _ _ _ _ _ _ _ _ _ _ _ (dka_h _ _ _ _ _ _ _ _ _ _ _ HA0)) as Hret.
  assert (Hret1 : ret_ok (getr regs 1)) by (rewrite P1; exact Hret).
  rewrite (core_g_chain gzh flush ds).
  destruct (FRONT regs P10 P11 P2 P1 HFP) as (R1 & M1 & m1 & Hms1 & Hag & HDI1 & K3 & K4 & Hpost).
  assert (AW : forall F G m m', agree_out F m m' -> agree_out (F ++ G) m m').
  { intros F G m m' H. eapply agree_out_weaken; [exact H|]. intros x Hx. apply in_franges_appA. left. exact Hx. }
  destruct (front_g flush ds) as [X [rc|]] eqn:EF; cbn [fst snd ret_k] in *.
  - destruct Hpost as (HAF1 & HFR1 & HHP1 & A2 & A10).
    destruct (EPI R1 regs M1 HAF1 HFR1 A2 Hret1) as (R' & Hms' & B2 & Bs & Bn).
    rewrite P1 in Hms'. exists R', M1, m1, mem.
    split; [eapply mstepsF_trans; [exact Hms1 | exact Hms']|].
    split; [exact (AW [(SP, DEFL_FR6a)] (FrameA.fake_out L) mem m1 Hag)|].
    split; [exact (anchorA_refl ROM mem S p zp ds flush ra sp K L HA0)|].
    split; [exact HDI1|]. split; [exact HAF1|]. split; [exact HHP1|].
    split; [rewrite (Bn 10%bv eq_refl); exact A10|]. split; [exact B2|].
    split; [apply (reg_finA R' R1 regs); [rewrite B2, P2; reflexivity | exact Bs | exact Bn | exact K3 | exact K4]|].
    split; [rewrite (Bs 1%bv eq_refl); exact P1|].
    exact (fk_of_agreeA _ _ _ _ Hag).
  - destruct Hpost as (HAFD1 & HREG1).
    assert (HOKX : ok_front X) by (apply HOK; first [exact EF | reflexivity]).
    destruct (toepi_front X EF HOKX HA0 R1 regs m1 M1 ltac:(rewrite K4; exact P4) HDI1 HAFD1 HREG1)
      as (R2 & M2 & m1' & m0 & Hms2 & Hag2 & Han & HDI2 & HAF2 & HFR2 & HHP2 & A2 & A10 & K3' & K4' & HFK2).
    destruct (EPI R2 regs M2 HAF2 HFR2 A2 Hret1) as (R' & Hms' & B2 & Bs & Bn).
    rewrite P1 in Hms'. exists R', M2, m1', m0.
    split; [eapply mstepsF_trans; [exact Hms1|]; eapply mstepsF_trans; [exact Hms2 | exact Hms']|].
    split; [eapply agree_out_trans;
              [exact (AW [(SP, DEFL_FR6a)] (FrameA.fake_out L) mem m1 Hag)
              | exact Hag2]|].
    split; [exact Han|].
    split; [exact HDI2|]. split; [exact HAF2|]. split; [exact HHP2|].
    split; [rewrite (Bn 10%bv eq_refl); exact A10|]. split; [exact B2|].
    split; [apply (reg_finA R' R2 regs); [rewrite B2, P2; reflexivity | exact Bs | exact Bn | rewrite K3'; exact K3
                                         | rewrite K4'; exact K4]|].
    split; [rewrite (Bs 1%bv eq_refl); exact P1|].
    exact (fk_keep_transA _ _ _ _ _ (fk_of_agreeA _ _ _ _ Hag) HFK2).
Qed.

(** * The call in the whole-call contract's form (D6A/DeflApiF6a.deflate_run6agF's post), given the AF narrowing at
    exit (FR = 352 to 0: the frame's shadow, open with                  item 4); r2: at the anchor the chain hands on *)
Hypothesis KFR : DEFL_FR6a <= K.
Hypothesis AFN : forall m0 m1 M X, ANC m0 -> agree_out ((SP, DEFL_FR6a) :: FrameA.fake_out L) mem m1 ->
  DeflKit6a.DI ROM m0 S p zp ds sp K DEFL_FR6a m1 M X -> AF M -> AF6a S p zp ds sp K 0 M.

Theorem deflate_postA : forall regs,
  getr regs 10 = zw strm -> getr regs 11 = zw flush -> getr regs 2 = zw sp -> getr regs 1 = ra ->
  getr regs 4 = zw RTlsA.RATP_A -> FPRE ->
  (forall X, front_g flush ds = (X, None) -> ok_front X) ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs (zw AddrAU.f_deflate) mem s6a_rom) (mkst R ra m' s6a_rom)
    /\ ZR6a m' S p zp (fst (deflate_core_g gzh ds flush)) /\ AF6a S p zp ds sp K 0 m'
    /\ getr R 10 = zw (snd (deflate_core_g gzh ds flush))
    /\ getr R 2 = zw sp
    /\ (forall r : reg, reg_in r LZ_CLOB = false -> getr R r = getr regs r)
    /\ agree_out (ZRFo K S sp p zp ds (Z.of_nat (length (cs_out_rev (ds_strm (fst (deflate_core_g gzh ds flush))))))
                  ++ FrameA.fake_out L) mem m'
    /\ rod6a m'
    /\ ROM m'
    /\ (forall x, mem x <> None -> m' x <> None)
    /\ lzk ds (fst (deflate_core_g gzh ds flush))
    /\ AHEAPa L RNG st LB m'
    /\ getr R 1 = ra
    /\ FrameA.fk_keep_out (ZRFo K S sp p zp ds (Z.of_nat (length (cs_out_rev (ds_strm (fst (deflate_core_g gzh ds flush)))))))
                          LB mem m'.
Proof using AFN EPI FRONT HA0 KFR ST_BLK ST_BLKF ST_COM ST_EX0 ST_EXB ST_EXT ST_GZ0 ST_GZN ST_GZR ST_HCRC ST_HT ST_INIT0 ST_INIT1 ST_NAME ST_TRL.
  intros regs P10 P11 P2 P1 P4 HFP HOK.
  destruct (deflate_chainA regs P10 P11 P2 P1 P4 HFP HOK)
    as (R & M & m1 & m0 & Hms & Hag & Han & HDI & HAF & HHP & A10 & A2 & Hfr & A1 & HFK).
  pose proof Han as (Ham & Hgm & _).
  assert (Hag0 : agree_out ((SP, DEFL_FR6a) :: FrameA.fake_out L) m0 m1).
  { intros x Hx. pose proof (Ham x ltac:(intro H; apply Hx; cbn [in_franges]; right; exact H)) as E1.
    pose proof (Hag x Hx) as E2. congruence. }
  destruct (DI_finA ROM m0 S p zp ds sp K DEFL_FR6a ((SP, DEFL_FR6a) :: FrameA.fake_out L) (FrameA.fake_out L)
              m1 M _ ltac:(unfold DEFL_FR6a; lia) HDI Hag0)
    as (HZ & HagO & Hrod & HROM & Hgr & Hk).
  { intros x Hx. apply in_franges_appA. cbn [in_franges] in Hx. destruct Hx as [Hx|Hx]; [left | right; exact Hx].
    unfold ZRFo. cbn [in_franges]. left. lia. }
  exists R, M.
  split; [replace (zw AddrAU.f_deflate) with ((waddr! AddrAU.f_deflate) : word) by (apply bv_eq; reflexivity); exact Hms|].
  split; [exact HZ|]. split; [exact (AFN m0 m1 M _ Han Hag HDI HAF)|]. split; [exact A10|]. split; [exact A2|].
  split; [exact Hfr|].
  split; [intros x Hx; pose proof (Ham x ltac:(intro H; apply Hx; apply in_franges_appA; right; exact H)) as E1;
          pose proof (HagO x Hx) as E2; congruence|].
  split; [exact Hrod|]. split; [exact HROM|]. split; [intros x Hx; exact (Hgr x (Hgm x Hx))|].
  split; [exact Hk|]. split; [exact HHP|]. split; [exact A1|].
  (* r4: outside ZRFo, DI's agreement (inside ZRFo) and the chain's keep (outside the frame, inside ZRFo) *)
  intros a Ha HnZ Hlv.
  pose proof HDI as (_ & HR & _).
  pose proof HR as (_ & _ & _ & _ & _ & _ & (_ & _ & HAG & _ & _) & _).
  assert (F0 : 0 <= DEFL_FR6a) by (unfold DEFL_FR6a; lia).
  assert (E1 : M (Z_to_bv 64 a) = m1 (Z_to_bv 64 a)).
  { apply HAG. change (Z_to_bv 64 a) with (zw a). rewrite u_zw_small by exact Ha.
    intro Hx. apply HnZ. clear - Hx F0. unfold DeflKit6a.GDo, ZRFo in *. cbn [in_franges] in Hx |- *. lia. }
  rewrite E1. apply HFK; [exact Ha| |exact Hlv].
  intro Hx. apply HnZ. clear - Hx KFR. unfold ZRFo. cbn [in_franges] in Hx |- *. lia.
Qed.

End Chain.
End FXG.
