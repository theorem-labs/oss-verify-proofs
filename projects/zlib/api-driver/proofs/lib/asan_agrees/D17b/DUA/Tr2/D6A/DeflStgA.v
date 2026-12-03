(*           (                  )             WHOLE RETARGET to the r2 ASan pin (api r2         , ASan         , lps
           ) of 11-15         D17b/D6A/DeflStgA.v (md5                                 ) by           's recipe (      
           relabel_a1 -> repath_a1 -> strmap_a1 apply; hand rows: none apply); names kept (   (c)). relabel left every
   AddrA.f_deflate + offset as it is: the ASan deflate() has the same size on both pins, byte-compare class RELOC-UB
   (                             ), so the frame size (DEFL_FR6a), the stage entries and the frame slots are unchanged.
   Only the module paths moved (D17b.D6A / D17b.AsanW / D17b.DUA.X -> D17b.DUA.Tr2...). *)
(*                    (ASan deflate() cut, G0's statement and map;          ): the machine-piece statement every
   deflate() group proves for its stage, in the footprint form, and G6 chains. ASan deflate (AddrA.f_deflate, 14756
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
   a131.dis / a14.dis): the frame is 336 bytes (`add sp,sp,-336`, [a1115]), the 13 saves at SP + 232 .. SP + 328,
   the epilogue at +0x29d0 ([a1115]); the front stores 13 slots once (SPLD; S + 76 now stays in s5), the GZIP test
   stores S + 56 at SP + 152 and S + 76 at SP + 32 for the header stages (SPLD176, the name kept), and strm + 24 sits
   at SP + 144 from the front until COMMENT reuses the slot (+0x1b40; SPLD144 at [d144] stages); the shadow base
   is s2 and the registers between stages are re-measured (dreg_of;        's defl_symb_cont / defl_livein runs).
   The stage entries (dstg_pc) were already the 1.4 offsets (the reloc14 pass) and keep their names and graph. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6S Require Import DS6 DeflSlow6_1_free DeflSlow6_2_free.   (*            CalleeKits6_free dropped (no name cited;              no api-driver text imports S6Adler*;                  ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2 RomRead TreesRod FlushBlockModel BitsLib BuildTreeLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a DS6a DKBase6a TreesRod6a TreesApi6a TrApi6a DeflBlkApi6a DeflKit6a ShadowE1 ShadowSym Callee6a CalleeF6a CalleeFk6a DeflKitA6a TrSmallApiF6a DeflKitF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require FrameA.
Import ListNotations.
Local Open Scope Z_scope.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(* deflate()'s frame: 336 bytes at zlib 1.4 ([a1115] `add sp,sp,-336`; 1.3.1: 352) *)
Definition DEFL_FR6a : Z := 336.

(** * The stage entries. Every one is the first pc of a C-level stage of deflate(); the code jumps between them
    directly where it knows the status (jump threading: GZIP and EXTRA go straight to NAME, INIT with wrap 0 and the
    header tests with status 113 straight to the block part, the front with status 666 and no input to its
    FINISH-state entry). Offsets from AddrA.f_deflate. *)
Inductive dstgA : Type :=
| D_INIT   (* +0x4e4:  status 42: the zlib header (or wrap 0 -> BUSY) *)
| D_GZ     (* +0x8a0:  the GZIP_STATE test, then the gzip header with or without a record *)
| D_EX     (* +0x10fc: the EXTRA_STATE test, then EXTRA *)
| D_EXB    (* +0x1104: EXTRA's body, past the test (status 69 known): the GZIP record path's exit *)
| D_HT     (* +0x14a0: the HCRC / COMMENT / NAME status tests *)
| D_NAME   (* +0x1620: NAME *)
| D_COM    (* +0x1abc: COMMENT *)
| D_HCRC   (* +0x1f40: HCRC, BUSY, flush_pending *)
| D_BLK    (* +0x2108: the block test, the strategy call, the block_done branches *)
| D_BLKF   (* +0x2120: the block test's FINISH-state entry (status 666, avail_in 0: from the front) *)
| D_TRL.   (* +0x27a8: flush != Z_FINISH, the wrap tests, the trailer *)

Definition dstg_pc (g : dstgA) : word :=
  match g with
  | D_INIT => (waddr! (AddrA.f_deflate + 0x4e4))
  | D_GZ => (waddr! (AddrA.f_deflate + 0x8a0))
  | D_EX => (waddr! (AddrA.f_deflate + 0x10fc))
  | D_EXB => (waddr! (AddrA.f_deflate + 0x1104))
  | D_HT => (waddr! (AddrA.f_deflate + 0x14a0))
  | D_NAME => (waddr! (AddrA.f_deflate + 0x1620))
  | D_COM => (waddr! (AddrA.f_deflate + 0x1abc))
  | D_HCRC => (waddr! (AddrA.f_deflate + 0x1f40))
  | D_BLK => (waddr! (AddrA.f_deflate + 0x2108))
  | D_BLKF => (waddr! (AddrA.f_deflate + 0x2120))
  | D_TRL => (waddr! (AddrA.f_deflate + 0x27a8))
  end.

(* the epilogue: every return of deflate() after the prologue comes here with a0 = the result *)
Definition pc_epiA : word := (waddr! (AddrA.f_deflate + 0x29d0)).

(* the header stages, which also have SP + 152 = S + 56 and SP + 32 = S + 76 (SPLD176) *)
Definition dhdr (g : dstgA) : bool :=
  match g with D_EX | D_EXB | D_HT | D_NAME | D_COM | D_HCRC => true | _ => false end.

(* zlib 1.4: the stages at whose entry SP + 144 = strm + 24 (SPLD144): from the front to COMMENT's entry *)
Definition d144 (g : dstgA) : bool :=
  match g with D_INIT | D_GZ | D_EX | D_EXB | D_HT | D_NAME | D_COM => true | _ => false end.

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
  cell s6a_segs m (SP + 328) 8 (bv_unsigned (getr regs0 1))
  /\ cell s6a_segs m (SP + 320) 8 (bv_unsigned (getr regs0 8))
  /\ cell s6a_segs m (SP + 312) 8 (bv_unsigned (getr regs0 9))
  /\ cell s6a_segs m (SP + 304) 8 (bv_unsigned (getr regs0 18))
  /\ cell s6a_segs m (SP + 296) 8 (bv_unsigned (getr regs0 19))
  /\ cell s6a_segs m (SP + 288) 8 (bv_unsigned (getr regs0 20))
  /\ cell s6a_segs m (SP + 280) 8 (bv_unsigned (getr regs0 21))
  /\ cell s6a_segs m (SP + 272) 8 (bv_unsigned (getr regs0 22))
  /\ cell s6a_segs m (SP + 264) 8 (bv_unsigned (getr regs0 23))
  /\ cell s6a_segs m (SP + 256) 8 (bv_unsigned (getr regs0 24))
  /\ cell s6a_segs m (SP + 248) 8 (bv_unsigned (getr regs0 25))
  /\ cell s6a_segs m (SP + 240) 8 (bv_unsigned (getr regs0 26))
  /\ cell s6a_segs m (SP + 232) 8 (bv_unsigned (getr regs0 27)).

(* the front's spill slots at zlib 1.4 (stored once, at +0x224 .. +0x294 and +0x46c .. +0x478; read by the stages);
   x / 2 ^ 3 + 2147450880 is the address of x's shadow byte.  1.3.1 also kept S + 76 (now in s5) and strm + 24 (now
   SPLD144, until COMMENT) here, at other offsets. *)
Definition SPLD (m : word -> option byte) : Prop :=
  cell s6a_segs m (SP + 96) 8 ((strm + 8) / 2 ^ 3 + 2147450880) /\ cell s6a_segs m (SP + 104) 8 (strm + 8)
  /\ cell s6a_segs m (SP + 112) 8 ((S + 76) / 2 ^ 3 + 2147450880) /\ cell s6a_segs m (SP + 120) 8 S
  /\ cell s6a_segs m (SP + 160) 8 flush /\ cell s6a_segs m (SP + 168) 8 ((strm + 24) / 2 ^ 3 + 2147450880)
  /\ cell s6a_segs m (SP + 176) 8 ((S + 8) / 2 ^ 3 + 2147450880) /\ cell s6a_segs m (SP + 184) 8 (S + 8)
  /\ cell s6a_segs m (SP + 192) 8 ((S + 40) / 2 ^ 3 + 2147450880) /\ cell s6a_segs m (SP + 200) 8 (S + 40)
  /\ cell s6a_segs m (SP + 208) 8 (strm + 32) /\ cell s6a_segs m (SP + 216) 8 ((strm + 32) / 2 ^ 3 + 2147450880)
  /\ cell s6a_segs m (SP + 224) 8 strm.

(* the header stages' slots, stored at the GZIP test (+0x8a8 / +0x8ac): &s->gzhead = S + 56 at SP + 152 and S + 76 at
   SP + 32 (zlib 1.4; the name is 1.3.1's, where &s->gzhead alone sat at SP + 176) *)
Definition SPLD176 (m : word -> option byte) : Prop :=
  cell s6a_segs m (SP + 152) 8 (S + 56) /\ cell s6a_segs m (SP + 32) 8 (S + 76).

(* zlib 1.4: strm + 24 at SP + 144, stored by the front (+0x47c) and kept until COMMENT reuses the slot (+0x1b40) *)
Definition SPLD144 (m : word -> option byte) : Prop := cell s6a_segs m (SP + 144) 8 (strm + 24).

(* the frame, the footprint facts and (r1) the heap at a stage entry *)
Definition AFD (g : dstgA) (m : word -> option byte) (regs0 : bvmap 5 word) : Prop :=
  AF m /\ FRMSD m regs0 /\ SPLD m /\ ((dhdr g = true -> SPLD176 m) /\ (d144 g = true -> SPLD144 m))
  /\ AHEAPa L RNG st LB m.

(** * The registers at a stage entry: (register, value) pairs, zlib 1.4. sp, s2 (the shadow base), s11 (S) and a3 (strm)
    at every entry; the rest as the stage's code (and the stages it hands on to) reads them: s0 = shadow of strm + 56,
    s10 = strm + 32, s7 = strm + 56, s9 = S + 40, s6 = its shadow, s8 = strm + 24 (the header registers); s5 = S + 76
    (not at NAME / COMMENT, which clobber it; HCRC has it again); s3 = S + 56 from the GZIP test on; a0 = status at
    GZIP and EXTRA's test, the shadow of S + 8 at the header tests (D_HT); a1 = flush.  Measured on the 1.4 listing
    (       's                       the value on every incoming path;                         what each entry reads),
    in the 1.3.1 lists' shape (1.3.1 kept S + 8 in s1 and its shadow in s10; 1.4 reads them from SP + 184 / 176). *)
Definition dreg_of (g : dstgA) (X : deflate_state) : list (reg * Z) :=
  let core := [(2%bv, SP); (18%bv, 2147450880); (27%bv, S); (13%bv, strm)] in
  let hdr := [(8%bv, (strm + 56) / 2 ^ 3 + 2147450880); (26%bv, strm + 32); (23%bv, strm + 56); (25%bv, S + 40);
              (22%bv, (S + 40) / 2 ^ 3 + 2147450880); (24%bv, strm + 24)] in
  match g with
  | D_INIT => core ++ hdr ++ [(11%bv, flush); (21%bv, S + 76)]
  | D_GZ => core ++ hdr ++ [(10%bv, ds_status X); (11%bv, flush); (21%bv, S + 76)]
  | D_EX => core ++ hdr ++ [(10%bv, ds_status X); (11%bv, flush); (21%bv, S + 76); (19%bv, S + 56)]
  | D_HT => core ++ hdr ++ [(10%bv, (S + 8) / 2 ^ 3 + 2147450880); (11%bv, flush); (21%bv, S + 76); (19%bv, S + 56)]
  | D_EXB => core ++ hdr ++ [(21%bv, S + 76); (19%bv, S + 56)]
  | D_NAME | D_COM => core ++ hdr ++ [(19%bv, S + 56)]
  | D_HCRC => core ++ [(19%bv, S + 56); (21%bv, S + 76); (26%bv, strm + 32); (25%bv, S + 40);
                       (22%bv, (S + 40) / 2 ^ 3 + 2147450880)]
  | D_BLK | D_BLKF => core ++ [(11%bv, flush); (21%bv, S + 76); (26%bv, strm + 32)]
  | D_TRL => core ++ [(11%bv, flush)]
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
