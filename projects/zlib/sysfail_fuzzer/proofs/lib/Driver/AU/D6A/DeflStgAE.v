(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib BuildTreeLib DeflM STower.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import
  ZIface DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import DS6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import DKBase6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import TreesRod6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import TreesApi6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import TrApi6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import DeflBlkApi6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import DeflBlkApi6aE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import ZsPtrsZin0S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import DeflKit6aE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Callee6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import CalleeFk6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import DeflKitA6aE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import TrSmallApiF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import DeflKitF6aE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameA.
Import ListNotations.
Local Open Scope Z_scope.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Definition DEFL_FR6a : Z := 256.
Inductive dstgA : Type :=
| D_INIT
| D_GZ
| D_EX
| D_EXB
| D_HT
| D_NAME
| D_COM
| D_HCRC
| D_BLK
| D_BLKF
| D_TRL.
Definition dstg_pc (g : dstgA) : word :=
  match g with
  | D_INIT => (waddr! (AddrAUS.f_deflate + 0x41c))
  | D_GZ => (waddr! (AddrAUS.f_deflate + 0x724))
  | D_EX => (waddr! (AddrAUS.f_deflate + 0x1480))
  | D_EXB => (waddr! (AddrAUS.f_deflate + 0x1488))
  | D_HT => (waddr! (AddrAUS.f_deflate + 0x178c))
  | D_NAME => (waddr! (AddrAUS.f_deflate + 0x1bb4))
  | D_COM => (waddr! (AddrAUS.f_deflate + 0x1f38))
  | D_HCRC => (waddr! (AddrAUS.f_deflate + 0x2274))
  | D_BLK => (waddr! (AddrAUS.f_deflate + 0x24d0))
  | D_BLKF => (waddr! (AddrAUS.f_deflate + 0x24e8))
  | D_TRL => (waddr! (AddrAUS.f_deflate + 0x2814))
  end.
Definition pc_epiA : word := (waddr! (AddrAUS.f_deflate + 0x2c08)).
Definition dhdr (g : dstgA) : bool :=
  match g with D_EX | D_EXB | D_HT | D_NAME | D_COM | D_HCRC => true | _ => false end.
Section Stage.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word)
          (sp : Z) (RNG : footprint) (K : Z).
Variable AHEAPa : ABase.alayout -> footprint -> AsanCtrl.astate -> list ABase.ablock -> (word -> option byte) -> Prop.
Variables (L : ABase.alayout) (st : AsanCtrl.astate) (LB : list ABase.ablock).
Local Abbreviation strm := (p_strm p).
Local Abbreviation SP := (sp - DEFL_FR6a).
Hypothesis HA : DKHA ROM mem S p zp ds flush ra sp K DEFL_FR6a.
Hypothesis HF : DKF RNG K S sp p zp ds.
Local Abbreviation DI := (DeflKit6aE.DI ROM mem S p zp ds sp K DEFL_FR6a).
Local Abbreviation AF := (AF6a S p zp ds sp K DEFL_FR6a).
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
Definition SPLD (m : word -> option byte) : Prop :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (SP + 56) 8 ((strm + 32) / 2 ^ 3 + 2147450880)
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (SP + 64) 8 (strm + 32)
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (SP + 72) 8 ((S + 76) / 2 ^ 3 + 2147450880)
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (SP + 80) 8 (S + 76)
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (SP + 88) 8 (S + 8)
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (SP + 96) 8 ((S + 8) / 2 ^ 3 + 2147450880)
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (SP + 104) 8 ((strm + 8) / 2 ^ 3 + 2147450880)
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (SP + 112) 8 (strm + 8)
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (SP + 120) 8 flush
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (SP + 136) 8 ((S + 40) / 2 ^ 3 + 2147450880)
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (SP + 144) 8 strm.
Definition SPLD176 (m : word -> option byte) : Prop := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (SP + 128) 8 (S + 56).
Definition AFD (g : dstgA) (m : word -> option byte) (regs0 : bvmap 5 word) : Prop :=
  AF m /\ FRMSD m regs0 /\ SPLD m /\ (dhdr g = true -> SPLD176 m)
  /\ AHEAPa L RNG st LB m.
Definition dreg_of (g : dstgA) (X : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state) : list (reg * Z) :=
  let core := [(2%bv, SP); (21%bv, 2147450880); (19%bv, S); (8%bv, S + 40)] in
  let fs := [(11%bv, flush); (12%bv, strm)] in
  let s32r := [(20%bv, strm + 32); (22%bv, (strm + 32) / 2 ^ 3 + 2147450880)] in
  let s8r := [(23%bv, S + 8); (24%bv, (S + 8) / 2 ^ 3 + 2147450880)] in
  match g with
  | D_INIT | D_BLK | D_BLKF => core ++ fs ++ s32r ++ s8r
  | D_GZ | D_EX => core ++ [(10%bv, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_status X)] ++ fs ++ s8r
  | D_EXB | D_NAME | D_COM | D_HCRC => core
  | D_HT => core ++ fs ++ s8r
  | D_TRL => core ++ fs
  end.
Definition dregA (g : dstgA) (X : deflate_state) (R : bvmap 5 word) : Prop :=
  forall r v, In (r, v) (dreg_of g X) -> getr R r = zw v.
Definition dstg_stmtA (g : dstgA) (pre : deflate_state -> Prop) (stg : deflate_state -> deflate_state * option Z)
    (next : deflate_state -> dstgA) (post : deflate_state -> deflate_state -> Prop) : Prop :=
  forall regs (regs0 : bvmap 5 word) m1 m X,
    DI m1 m X -> AFD g m regs0 -> dregA g X regs -> pre X ->
    exists R M m1',
      mstepsF s6a_segs RNG (mkst regs (dstg_pc g) m s6a_rom)
             (mkst R (match snd (stg X) with None => dstg_pc (next (fst (stg X))) | Some _ => pc_epiA end) M s6a_rom)
      /\ agree_out ((SP, DEFL_FR6a) :: FrameA.fake_out L) m1 m1'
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
