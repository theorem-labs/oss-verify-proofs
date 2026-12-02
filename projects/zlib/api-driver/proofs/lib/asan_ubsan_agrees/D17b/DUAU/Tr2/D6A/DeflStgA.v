(*            (shared C5               , rules                ):                             ,                 11-15 text                          (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* b4 DRAFT r2, UNBUILT (          , seat of             ): the both twin of this text, the stage map READ on
   both-patched.dis and written by                    (table                           ; the
   definitions dstg_pc, pc_epiA, dhdr, SPLD, SPLD176, dreg_of below are that tool's text, byte for byte):
   the frame 256 (l.99523), the 13 saves at SP + 152 .. SP + 248 (l.99524-     ), the epilogue +0x2c08 (l.102341);
   the eleven stage entries (each the target of the both code's own branch where the ASan code has the same branch);
   the front's 11 spill slots, each stored once (SPLD), and the GZIP test's one slot SP + 128 = S + 56 (SPLD176, the
   name kept); the registers handed to each entry (dreg_of): exactly what the code from the entry reads before
   writing it (                   , which gives the ASan text's lists back on the ASan listing), each with the value
   it has on every incoming path (       's defl_symb_cont, my copy).
   RE-STATED against the ASan text (               ): S and S + 40 are registers here (s3, s0), not slots; the shadow
   base is s5; strm is a2; there is NO slot for strm + 24 (the ASan text's SPLD144 and d144 are gone: no entry of the
   both code reads such a slot); S + 76 is a front slot (SP + 80), so the GZIP test stores one slot, not two. *)
(*                    (ASan deflate() cut, G0's statement and map;          ): the machine-piece statement every
   deflate() group proves for its stage, in the footprint form, and G6 chains. ASan deflate (AddrAU.f_deflate, 14756
   bytes) keeps its state in a 352-byte frame like deflate_stored's: the 13 saved registers at SP + 248 .. SP + 344
   (FRMSD) and 15 spill slots the front writes once and every stage reads (SPLD), plus SP + 176 = S + 56 (&s->gzhead),
   written at the GZIP test (+0x8a8) and read by the header stages. Between stages the code keeps a few registers;
   [dreg_of g] lists, for each stage entry g, exactly the registers the code from g reads before writing them
   (measured with                     ) or hands on to the next stage, and their values (                  , every
   incoming edge checked). The stage functions [stg] are the model's (image-free D6U Defl6g_M / Defl6h_M / Defl6x_G
   stages); [pre] is the group's own premise, chained by G6. Statements only.
   r1 DRAFT (unit-d       , for         to adopt or change; G6, unit-d        /       ): an eleventh entry D_EXB at
   +0x10f4 (the EXTRA body: the GZIP record path jumps there, and D_EX's status test falls through to it); the frame facts
   carry the heap (AHEAPa L RNG st LB); the statement keeps gp / tp, lets the memory DI is relative to move inside the
   fake frame (a block function's build_tree frame), and hands a post X X' on to the next stage.
   r2 (       , after lz_contract6aF r4; unit-d's item (f), unit-d's YES       ): the post keeps the live blocks and
   live fake frames of LB in the memory DI is relative to (m1 -> m1'), outside deflate()'s own frame: W is the non-fake
   part of the stage's own agree list. With DI at both ends (DI keeps everything outside the stream's regions, which
   lz_apart_fake keeps apart from the fake region) the chain gets deflate_run6agF's fk_keep_out over ZRFo.
                      (zlib 1.4;             's              ; map                              , from s3's
   a131.dis / a14.dis): the frame is 336 bytes (`add sp,sp,-336`), the 13 saves at SP + 232 .. SP + 328,
   the epilogue at +0x29d0; the front stores 13 slots once (SPLD; S + 76 now stays in s5), the GZIP test
   stores S + 56 at SP + 152 and S + 76 at SP + 32 for the header stages (SPLD176, the name kept), and strm + 24 sits
   at SP + 144 from the front until COMMENT reuses the slot (+0x1b40; SPLD144 at [d144] stages); the shadow base
   is s2 and the registers between stages are re-measured (dreg_of;        's defl_symb_cont / defl_livein runs).
   The stage entries (dstg_pc) were already the 1.4 offsets (the reloc14 pass) and keep their names and graph. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflBlkApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKit6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrSmallApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameA.
Import ListNotations.
Local Open Scope Z_scope.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* deflate()'s frame in the both image: 256 bytes (both-patched.dis l.99523; the ASan image: 336) *)
Definition DEFL_FR6a : Z := 256.

(** * The stage entries. Every one is the first pc of a C-level stage of deflate(); the code jumps between them
    directly where it knows the status (jump threading: GZIP and EXTRA go straight to NAME, INIT with wrap 0 and the
    header tests with status 113 straight to the block part, the front with status 666 and no input to its
    FINISH-state entry). Offsets from AddrAU.f_deflate, in the both image (the names and the graph are the ASan
    text's). *)
Inductive dstgA : Type :=
| D_INIT   (* status 42: the zlib header (or wrap 0 -> BUSY) *)
| D_GZ     (* the GZIP_STATE test, then the gzip header with or without a record *)
| D_EX     (* the EXTRA_STATE test, then EXTRA *)
| D_EXB    (* EXTRA's body, past the test (status 69 known): the GZIP record path's exit *)
| D_HT     (* the HCRC / COMMENT / NAME status tests *)
| D_NAME   (* NAME *)
| D_COM    (* COMMENT *)
| D_HCRC   (* HCRC, BUSY, flush_pending *)
| D_BLK    (* the block test, the strategy call, the block_done branches *)
| D_BLKF   (* the block test's FINISH-state entry (status 666, avail_in 0: from the front) *)
| D_TRL.   (* flush != Z_FINISH, the wrap tests, the trailer *)

Definition dstg_pc (g : dstgA) : word :=
  match g with
  | D_INIT => (waddr! (AddrAU.f_deflate + 0x41c))
  | D_GZ => (waddr! (AddrAU.f_deflate + 0x724))
  | D_EX => (waddr! (AddrAU.f_deflate + 0x1480))
  | D_EXB => (waddr! (AddrAU.f_deflate + 0x1488))
  | D_HT => (waddr! (AddrAU.f_deflate + 0x178c))
  | D_NAME => (waddr! (AddrAU.f_deflate + 0x1bb4))
  | D_COM => (waddr! (AddrAU.f_deflate + 0x1f38))
  | D_HCRC => (waddr! (AddrAU.f_deflate + 0x2274))
  | D_BLK => (waddr! (AddrAU.f_deflate + 0x24d0))
  | D_BLKF => (waddr! (AddrAU.f_deflate + 0x24e8))
  | D_TRL => (waddr! (AddrAU.f_deflate + 0x2814))
  end.

(* the epilogue: every return of deflate() after the prologue comes here with a0 = the result *)
Definition pc_epiA : word := (waddr! (AddrAU.f_deflate + 0x2c08)).

(* the header stages, which also have the GZIP test's slot (SPLD176) *)
Definition dhdr (g : dstgA) : bool :=
  match g with D_EX | D_EXB | D_HT | D_NAME | D_COM | D_HCRC => true | _ => false end.

Section Stage.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word)
          (sp : Z) (RNG : footprint) (K : Z).
(* r1: the heap (lz_contract6aF r2's AHEAPa; a block function may take and release a build_tree fake frame) *)
Variable AHEAPa : ABase.alayout -> footprint -> AsanCtrl.astate -> list ABase.ablock -> (word -> option byte) -> Prop.
Variables (L : ABase.alayout) (st : AsanCtrl.astate) (LB : list ABase.ablock).
Local Abbreviation strm := (p_strm p).
Local Abbreviation SP := (sp - DEFL_FR6a).
Hypothesis HA : DKHA ROM mem S p zp ds flush ra sp K DEFL_FR6a.
Hypothesis HF : DKF RNG K S sp p zp ds.
Local Abbreviation DI := (DeflKit6a.DI ROM mem S p zp ds sp K DEFL_FR6a).
Local Abbreviation AF := (AF6a S p zp ds sp K DEFL_FR6a).

(** * The frame *)
(* the saved registers (the prologue's stores; the epilogue's loads) *)
Definition FRMSD (m : word -> option byte) (regs0 : bvmap 5 word) : Prop :=
  cell s6a_segs m (SP + 248) 8 (bv_unsigned (getr regs0 1))
  /\ cell s6a_segs m (SP + 240) 8 (bv_unsigned (getr regs0 8))
  /\ cell s6a_segs m (SP + 232) 8 (bv_unsigned (getr regs0 9))
  /\ cell s6a_segs m (SP + 224) 8 (bv_unsigned (getr regs0 18))
  /\ cell s6a_segs m (SP + 216) 8 (bv_unsigned (getr regs0 19))
  /\ cell s6a_segs m (SP + 208) 8 (bv_unsigned (getr regs0 20))
  /\ cell s6a_segs m (SP + 200) 8 (bv_unsigned (getr regs0 21))
  /\ cell s6a_segs m (SP + 192) 8 (bv_unsigned (getr regs0 22))
  /\ cell s6a_segs m (SP + 184) 8 (bv_unsigned (getr regs0 23))
  /\ cell s6a_segs m (SP + 176) 8 (bv_unsigned (getr regs0 24))
  /\ cell s6a_segs m (SP + 168) 8 (bv_unsigned (getr regs0 25))
  /\ cell s6a_segs m (SP + 160) 8 (bv_unsigned (getr regs0 26))
  /\ cell s6a_segs m (SP + 152) 8 (bv_unsigned (getr regs0 27)).

(* the front's spill slots in the both image: each stored once (both-patched.dis l.99613 .. l.99756) and read by the
   stages; x / 2 ^ 3 + 2147450880 is the address of x's shadow byte.  The ASan image also kept S, S + 40 and the
   shadow of strm + 24 in slots; here S and S + 40 stay in s3 and s0, and nothing keeps strm + 24. *)
Definition SPLD (m : word -> option byte) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + 56) 8 ((strm + 32) / 2 ^ 3 + 2147450880)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + 64) 8 (strm + 32)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + 72) 8 ((S + 76) / 2 ^ 3 + 2147450880)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + 80) 8 (S + 76)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + 88) 8 (S + 8)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + 96) 8 ((S + 8) / 2 ^ 3 + 2147450880)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + 104) 8 ((strm + 8) / 2 ^ 3 + 2147450880)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + 112) 8 (strm + 8)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + 120) 8 flush
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + 136) 8 ((S + 40) / 2 ^ 3 + 2147450880)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + 144) 8 strm.

(* the header stages' slot, stored at the GZIP test (l.99982): &s->gzhead = S + 56 (the name is 1.3.1's; the ASan
   image stored S + 76 beside it, which is a front slot here) *)
Definition SPLD176 (m : word -> option byte) : Prop := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + 128) 8 (S + 56).

(* the frame, the footprint facts and (r1) the heap at a stage entry *)
Definition AFD (g : dstgA) (m : word -> option byte) (regs0 : bvmap 5 word) : Prop :=
  AF m /\ FRMSD m regs0 /\ SPLD m /\ (dhdr g = true -> SPLD176 m)
  /\ AHEAPa L RNG st LB m.

(** * The registers at a stage entry: (register, value) pairs, the both image. sp, s5 (the shadow base), s3 (S) and
    s0 (S + 40) at every entry; a1 = flush and a2 = strm where the code (or a stage it hands on to) reads them before
    loading them again; s7 = S + 8 and s8 = its shadow from the front to the header tests and in the block part;
    s4 = strm + 32 and s6 = its shadow at INIT and in the block part; a0 = status at GZIP and EXTRA's test.
    Measured on the both listing (                     what the code from each entry reads before writing it, to the
    end of the function;        's defl_symb_cont: the value on every incoming path), and checked by
                      , which wrote this definition. *)
Definition dreg_of (g : dstgA) (X : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state) : list (reg * Z) :=
  let core := [(2%bv, SP); (21%bv, 2147450880); (19%bv, S); (8%bv, S + 40)] in
  let fs := [(11%bv, flush); (12%bv, strm)] in
  let s32r := [(20%bv, strm + 32); (22%bv, (strm + 32) / 2 ^ 3 + 2147450880)] in
  let s8r := [(23%bv, S + 8); (24%bv, (S + 8) / 2 ^ 3 + 2147450880)] in
  match g with
  | D_INIT | D_BLK | D_BLKF => core ++ fs ++ s32r ++ s8r
  | D_GZ | D_EX => core ++ [(10%bv, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_status X)] ++ fs ++ s8r
  | D_EXB | D_NAME | D_COM | D_HCRC => core
  | D_HT => core ++ fs ++ s8r
  | D_TRL => core ++ fs
  end.

Definition dregA (g : dstgA) (X : deflate_state) (R : bvmap 5 word) : Prop :=
  forall r v, In (r, v) (dreg_of g X) -> getr R r = zw v.

(** * The machine-piece statement. From stage entry g, with the memory relation at X, the frame, the registers and
    the stage's premise: the code runs (in the footprint RNG) to the next stage's entry [next X'] with the relation
    at X' = fst (stg X), or, when the stage returns (snd (stg X) = Some rc), to the epilogue with a0 = rc.
    r1: gp / tp kept; the memory m1 the relation is taken against may move inside deflate()'s own frame (the
    stages' spill slots: DeflKit6a.DI_st_top writes both memories) and inside the fake frame (m1'); a post
    [post X X'] for the next stage when the stage goes on; the heap at the epilogue. *)
Definition dstg_stmtA (g : dstgA) (pre : deflate_state -> Prop) (stg : deflate_state -> deflate_state * option Z)
    (next : deflate_state -> dstgA) (post : deflate_state -> deflate_state -> Prop) : Prop :=
  forall regs (regs0 : bvmap 5 word) m1 m X,
    DI m1 m X -> AFD g m regs0 -> dregA g X regs -> pre X ->
    exists R M m1',
      mstepsF s6a_segs RNG (mkst regs (dstg_pc g) m s6a_rom)
             (mkst R (match snd (stg X) with None => dstg_pc (next (fst (stg X))) | Some _ => pc_epiA end) M s6a_rom)
      /\ agree_out ((SP, DEFL_FR6a) :: FrameA.fake_out L) m1 m1'
      (* r2 (f) (unit-d       , lz_contract6aF r4's window): the live blocks and live fake frames keep their bytes in
         the memory DI is relative to, outside deflate()'s own frame *)
      /\ FrameA.fk_keep_out [(SP, DEFL_FR6a)] LB m1 m1'
      /\ DI m1' M (fst (stg X))
      /\ getr R 3 = getr regs 3 /\ getr R 4 = getr regs 4
      /\ match snd (stg X) with
         | None => AFD (next (fst (stg X))) M regs0 /\ dregA (next (fst (stg X))) (fst (stg X)) R
                   /\ post X (fst (stg X))
         | Some rc => AF M /\ FRMSD M regs0 /\ AHEAPa L RNG st LB M /\ getr R 2 = zw SP /\ getr R 10 = zw rc
         end.

End Stage.
End FXG.
