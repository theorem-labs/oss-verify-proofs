(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec Hoare.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require SymEx2Expr SymEx2Tac MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require AdlerModel DeflateLz.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CkStmtF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ReadBufK6a.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Definition A6A_READ_BUF : Z := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_read_buf.
 
 
Definition RB_ZS6A : Z := 104.
 
Definition RB_CLOB6A : list reg := [5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 28; 29; 30; 31]%bv.

 
Definition rb_len6a (avail size : Z) : Z := if avail <? size then avail else size.

 
Definition rb_adler6a (wrap adler buf : Z) (bs : list byte) : Z :=
  if wrap =? 1 then OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.AdlerModel.adler32_z_spec adler buf bs
  else if wrap =? 2 then
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateLz.crc32_upd adler (map (fun b : byte => bv_unsigned b) bs)
  else adler.

 
Definition read_buf_run6aF : Prop :=
  forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (m0 : word -> option byte)
         (regs : bvmap 5 word) (strm buf size next_in avail total adler state wrap : Z) (bs : list byte) (usp : Z)
         (ra : word),
     
    1 <= strm -> strm mod 8 = 0 -> strm + RB_ZS6A <= 2 ^ 63 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m0
      strm 8 next_in ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m0
      (strm + 8) 4 avail ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m0
      (strm + 16) 8 total ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m0
      (strm + 56) 8 state ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m0
      (strm + 96) 8 adler ->
    1 <= state -> state mod 8 = 0 -> state + 56 <= 2 ^ 63 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m0
      (state + 48) 4 wrap ->
    (state + 52 <= strm \/ strm + RB_ZS6A <= state + 48) ->
    0 <= next_in < 2 ^ 64 -> 0 <= avail < 2 ^ 32 -> 0 <= size < 2 ^ 31 -> 0 <= total < 2 ^ 64 ->
    0 <= adler < 2 ^ 64 -> 0 <= wrap < 2 ^ 31 ->
    (wrap = 1 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.AdlerModel.adler_canon adler) ->
     
    Z.of_nat (length bs) = rb_len6a avail size ->
    (0 < rb_len6a avail size ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.rdn OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m0
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw next_in) (length bs) = Some bs
       /\ 1 <= next_in /\ next_in + rb_len6a avail size < 2 ^ 64
       /\ 1 <= buf /\ buf + rb_len6a avail size < 2 ^ 64
       /\ (buf + rb_len6a avail size <= next_in \/ next_in + rb_len6a avail size <= buf)
       /\ (buf + rb_len6a avail size <= strm \/ strm + RB_ZS6A <= buf)
       /\ (next_in + rb_len6a avail size <= strm \/ strm + RB_ZS6A <= next_in)
       /\ (buf + rb_len6a avail size <= state + 48 \/ state + 52 <= buf)
       /\ (buf + rb_len6a avail size <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.A_SHGOT
           \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.A_SHGOT + 8 <= buf)
       /\ (buf + rb_len6a avail size <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.A_SHVAR
           \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.A_SHVAR + 8 <= buf)
       /\ (buf + rb_len6a avail size <= usp - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ReadBufK6a.RB_STK6A \/ usp <= buf)
       /\ (next_in + rb_len6a avail size <= usp - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ReadBufK6a.RB_STK6A \/ usp <= next_in)
       /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped m0 buf (rb_len6a avail size)
       /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs
            m0 next_in (rb_len6a avail size)
       /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs
            m0 buf (rb_len6a avail size)
       /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m0 next_in (rb_len6a avail size)
       /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m0 buf (rb_len6a avail size)
       /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng buf (rb_len6a avail size)) ->
     
    (strm + RB_ZS6A <= usp - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ReadBufK6a.RB_STK6A \/ usp <= strm) -> (state + 52 <= usp - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ReadBufK6a.RB_STK6A \/ usp <= state + 48) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs
      m0 strm RB_ZS6A ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs
      m0 (state + 48) 4 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng strm RB_ZS6A ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng (state + 48) 4 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped m0 strm RB_ZS6A ->
    (strm + 24 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_lo \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi <= strm) ->
    (strm + RB_ZS6A <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_lo \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi <= strm + 96) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m0 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shbase_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs
      m0 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21.Ck6aStmt.ck_tabs_shz0 m0 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m0 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO <= usp - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ReadBufK6a.RB_STK6A -> usp <= 2 ^ 47 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs
      m0 usp OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ReadBufK6a.RB_STK6A ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped m0 (usp - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ReadBufK6a.RB_STK6A) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ReadBufK6a.RB_STK6A ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Hoare.ret_ok ra ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 1 = ra ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw usp ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw strm ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw buf ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 12 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw size ->
    

    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (usp - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ReadBufK6a.RB_STK6A) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ReadBufK6a.RB_STK6A ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG strm RB_ZS6A ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of strm)
      (Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz strm RB_ZS6A)) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (state + 48) 4 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (state + 48))
      (Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz (state + 48) 4)) ->
    (0 < rb_len6a avail size ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG next_in (rb_len6a avail size)
       /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG buf (rb_len6a avail size)
       /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG next_in (rb_len6a avail size)
       /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG buf (rb_len6a avail size)) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CkStmtF6a.ck_tabs_rngF RNG ->
    exists (regs' : bvmap 5 word) (m1 : word -> option byte),
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG
        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst regs
           (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw A6A_READ_BUF) m0
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst regs' ra m1
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs' 10
           = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (rb_len6a avail size)
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs' 2 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw usp
      /\ (forall r : reg, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in r RB_CLOB6A = false ->
            OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs' r = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs r)
      /\ (rb_len6a avail size = 0 ->
            OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.agree_out
              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_out usp OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ReadBufK6a.RB_STK6A) m0 m1)
      /\ (0 < rb_len6a avail size ->
            OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.rdn OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m1
              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw buf) (length bs) = Some bs
            /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs
                 m1 strm 8 (next_in + rb_len6a avail size)
            /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs
                 m1 (strm + 8) 4 (avail - rb_len6a avail size)
            /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs
                 m1 (strm + 16) 8 ((total + rb_len6a avail size) mod 2 ^ 64)
            /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs
                 m1 (strm + 96) 8 (rb_adler6a wrap adler buf bs)
            /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.agree_out
                 ((buf, rb_len6a avail size) :: (strm, 12) :: (strm + 16, 8) :: (strm + 96, 8)
                    :: OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_out usp OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ReadBufK6a.RB_STK6A) m0 m1)
      /\ (forall x, m0 x <> None -> m1 x <> None)
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m1
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs
           m1 usp OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ReadBufK6a.RB_STK6A.

End FXG.
