(*               (            helper;             brief,            MINE): D17b/DUAU/Tr2/D6A/DeflIfpA.v, the AU port
   of the 11-15 Both text D17b/Both/D6A/DeflIfpA.v (             , unreplayed, five-pattern guard OK, md5
   36a9eb3e607a9bd8dfddf9ccc0dd0fb8) by the Both route: port_r4 +             (           = r16 byte-identical),
   retarget_r5 +             (0 rows), then decscan r17 / relabel_au r17        (bundle                          ,
   TOOLS b06fdb61), every line decided.     by counted rules RX1 x1 (                c4313e9b, rules with meanings).
   No 2^16 / 2^31 value, no .got slot and no code-bound name in this text. Comment addresses: none (         
                      0 hits). Relabel data check: not needed (a statement text: one Definition, no walk, no data
   read). No proof in this text, so no Proof-using pin and no speed edit; the text after this header is the port byte
   for byte. *)
(* RETARGET     (                               ,                         ): RX1 x1 : the 11-15 image's decimal literals -> the AU image by name (meanings in the rules file) *)
(*            (shared C5               , rules                ):                             ,                 11-15 text                          (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* b4 (seat of             ): the both edition of the shared statement ifp_stmtA, made by                         from the ASan text: the statement is WORD FOR WORD the ASan one (it names no code point, register or frame number). On the both image deflate() does NOT inline flush_pending: every flush is `jal flush_pending` (both-patched.dis l.101012 EXTRA, l.101391 NAME ..), so the code addresses in the comment below are the ASan image's; an instance here is taken at a call. *)
(*                    (ASan deflate() gzip header stages;           item 2a): the shared statement for an inline copy
   of flush_pending in deflate()'s own frame. deflate() inlines flush_pending in its header byte loops (the
   _tr_flush_bits + __asan_memcpy pairs at 9a9b8 / 9aa48, 9ae18 / 9ae98, 9b2bc / 9b33c, 9bb38 / 9bbb8); the HCRC stage
   and the zlib header call the function instead (FlushPendF6a.call_fpA). The copies differ in their registers and
   spills, so the statement is one form every site instantiates: the site names its entry and exit pcs, the registers
   it needs at entry with its spills (PRE), the registers the copy may change (CLOB) and what it needs at exit (OUT,
   over the entry and exit registers and the memory). Post: the model's flush_pending; DI's base memory may move inside deflate()'s own frame (the
   copy's spills); the frame cells and the heap kept. The premise fp_preA is FlushPendF6a's (from Defl6x_2.HI by
   DflA6a_S.fp_preA_HI at the header states). Statement only. NEW. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflBlkApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKit6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrSmallApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflStgA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FlushPendF6a.
Import ListNotations.
Local Open Scope Z_scope.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section Ifp.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word)
          (sp : Z) (RNG : footprint) (K : Z).
Variable AHEAPa : ABase.alayout -> footprint -> AsanCtrl.astate -> list ABase.ablock -> (word -> option byte) -> Prop.
Variables (L : ABase.alayout) (st : AsanCtrl.astate) (LB : list ABase.ablock).
Local Abbreviation SP := (sp - DEFL_FR6a).
Local Abbreviation DI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI ROM mem S p zp ds sp K DEFL_FR6a).
Local Abbreviation AF := (AF6a S p zp ds sp K DEFL_FR6a).

(** * One inline copy of flush_pending, pc_in -> pc_out, at the site's registers and spills. r1: PRE and OUT see the
    memory too (the NAME / COMMENT copies read stage spills at SP + 48 / SP + 56 that SPLD does not hold, and a site
    may need its other spills kept: it states them, with their values, in PRE and OUT) *)
Definition ifp_stmtA (pc_in pc_out : word) (PRE : bvmap 5 word -> (word -> option byte) -> Prop) (CLOB : list reg)
    (OUT : bvmap 5 word -> bvmap 5 word -> (word -> option byte) -> Prop) : Prop :=
  forall regs (regs0 : bvmap 5 word) m1 m Y,
    DI m1 m Y -> AF m -> FRMSD sp m regs0 -> SPLD S p flush sp m -> AHEAPa L RNG st LB m ->
    getr regs 2 = zw SP -> PRE regs m -> FlushPendF6a.fp_preA ds Y ->
    exists R M m1',
      mstepsF s6a_segs RNG (mkst regs pc_in m s6a_rom) (mkst R pc_out M s6a_rom)
      /\ agree_out [(SP, DEFL_FR6a)] m1 m1' /\ DI m1' M (flush_pending Y) /\ AF M /\ FRMSD sp M regs0
      /\ SPLD S p flush sp M /\ AHEAPa L RNG st LB M
      /\ (forall r : reg, reg_in r CLOB = false -> getr R r = getr regs r) /\ OUT regs R M.

End Ifp.
End FXG.
