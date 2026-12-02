(*                      AU PORT (                  , owner          ; helper           on            's rows       ,
                          row D6A/DeflStgAX MINE): D17b/DUAU/Tr2/D6A/DeflStgAX.v from the 11-15 Both text
   D17b/Both/D6A/DeflStgAX.v (             , unreplayed; its md5 in port_r4's line below) by the Both route, bundle
                              port_r4 +             (module paths and short qualifiers only), retarget_r5 +             (no
   change). Walk-free (no zlib code is stepped). Statements as the 11-15 text.
   CHANGES after the port: PROOF-USING PIN (the lead's rule,            's relay) on its one Section lemma, stmtAX_of_stmtA:
   `Proof using.`, the list `Set Suggest Proof Using` printed for the unpinned port (closed arity unchanged).
   DECIMALS: decscan r17 (sentence-end literals, shadow sums, image bounds): 0 hits; no disassembly line in the comments.
   QUALIFIERS: every D17b constant of its closed statements resolves to the AU tree D17b.DUAU (Printing Fully Qualified
        ), none to an ASan D17b.DUA or 11-15 D17b.Both homonym. Input:          's D6A/DeflStgA (published). No stubs.
   Symbol plus offset only. *)
(*            (shared C5               , rules                ):                              ,                 11-15 text                           (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* unit-d            (ASan deflate() G6, for        's G4;                /       , unit-d       ): the block stages'
   statement (ST_BLK, ST_BLKF). DeflStgA r1's dstg_stmtA with two changes:
   - tp at entry (`getr regs 4 = zw RTlsA.RATP_A`): the lz contract needs it at the call;
   - a new anchor m0 after the stage: a block function may take build_tree's fake frame, which changes fake_out L, outside
     DI's write set Fd, so DI's BR half no longer holds at the call's memory mem. The stage hands on m0 (mem with the
     fake frame's new bytes), DKHA at m0 and DI at m0; the stages after it (D_TRL) run at m0.
   DRAFT for         (who owns the name) to adopt or change. Statements only. NEW.
   r1 DRAFT (       , for unit-d to take or change; DeflStgA r2's item (f)): the same keep line as dstg_stmtA's, right
   after the agree_out; stmtAX_of_stmtA passes it through. *)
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
  ZIface DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflBlkApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKit6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrSmallApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflStgA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameA.
Import ListNotations.
Local Open Scope Z_scope.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section Stage.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word)
          (sp : Z) (RNG : footprint) (K : Z).
Variable AHEAPa : ABase.alayout -> footprint -> AsanCtrl.astate -> list ABase.ablock -> (word -> option byte) -> Prop.
Variables (L : ABase.alayout) (st : AsanCtrl.astate) (LB : list ABase.ablock).
Local Abbreviation SP := (sp - DEFL_FR6a).
Local Abbreviation DI := (DeflKit6a.DI ROM mem S p zp ds sp K DEFL_FR6a).
Local Abbreviation AF := (AF6a S p zp ds sp K DEFL_FR6a).
Local Abbreviation AFDS := (AFD S p zp ds flush sp RNG K AHEAPa L st LB).
Local Abbreviation DREG := (dregA S p flush sp).

(** the memory a stage hands on as the next stages' anchor: mem changed at most in the fake frame, keeping mem's
    cells, with the kit's facts *)
Definition anchorA (m0 : word -> option byte) : Prop :=
  agree_out (FrameA.fake_out L) mem m0 /\ (forall x, mem x <> None -> m0 x <> None)
  /\ DKHA ROM m0 S p zp ds flush ra sp K DEFL_FR6a.

Definition dstg_stmtAX (g : dstgA) (pre : deflate_state -> Prop) (stg : deflate_state -> deflate_state * option Z)
    (next : deflate_state -> dstgA) (post : deflate_state -> deflate_state -> Prop) : Prop :=
  forall regs (regs0 : bvmap 5 word) m1 m X,
    getr regs 4 = zw RTlsA.RATP_A ->
    DI m1 m X -> AFDS g m regs0 -> DREG g X regs -> pre X ->
    exists R M m1' m0,
      mstepsF s6a_segs RNG (mkst regs (dstg_pc g) m s6a_rom)
             (mkst R (match snd (stg X) with None => dstg_pc (next (fst (stg X))) | Some _ => pc_epiA end) M s6a_rom)
      /\ agree_out ((SP, DEFL_FR6a) :: FrameA.fake_out L) m1 m1'
      (* r1 (DeflStgA r2's item (f)): the live blocks and live fake frames kept in m1 -> m1' outside deflate()'s frame *)
      /\ FrameA.fk_keep_out [(SP, DEFL_FR6a)] LB m1 m1'
      /\ anchorA m0 /\ DeflKit6a.DI ROM m0 S p zp ds sp K DEFL_FR6a m1' M (fst (stg X))
      /\ getr R 3 = getr regs 3 /\ getr R 4 = getr regs 4
      /\ match snd (stg X) with
         | None => AFDS (next (fst (stg X))) M regs0 /\ DREG (next (fst (stg X))) (fst (stg X)) R
                   /\ post X (fst (stg X))
         | Some rc => AF M /\ FRMSD sp M regs0 /\ AHEAPa L RNG st LB M /\ getr R 2 = zw SP /\ getr R 10 = zw rc
         end.

(** a stage that keeps the anchor *)
Lemma stmtAX_of_stmtA : forall g pre stg next post,
  DKHA ROM mem S p zp ds flush ra sp K DEFL_FR6a ->
  dstg_stmtA ROM mem S p zp ds flush sp RNG K AHEAPa L st LB g pre stg next post ->
  dstg_stmtAX g pre stg next post.
Proof using.
  intros g pre stg next post HA H regs regs0 m1 m X _ HDI HAF HREG Hpre.
  destruct (H regs regs0 m1 m X HDI HAF HREG Hpre) as (R & M & m1' & Hms & Hag & Hkp & HDI' & K3 & K4 & Hpost).
  exists R, M, m1', mem.
  split; [exact Hms|]. split; [exact Hag|]. split; [exact Hkp|].
  split; [split; [apply agree_out_refl | split; [intros x Hx; exact Hx | exact HA]]|].
  split; [exact HDI'|]. split; [exact K3|]. split; [exact K4 | exact Hpost].
Qed.

End Stage.
End FXG.
