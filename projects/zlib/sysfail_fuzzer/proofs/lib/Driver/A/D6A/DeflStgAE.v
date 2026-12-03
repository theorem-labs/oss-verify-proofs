(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S Require Import DS6 DeflSlow6_1_free DeflSlow6_2_free.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2 RomRead TreesRod FlushBlockModel BitsLib BuildTreeLib DeflM STower.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import Segs6a DS6a DKBase6a TreesRod6a TreesApi6a TrApi6a DeflBlkApi6a DeflKit6aE ShadowE1 ShadowSym Callee6a CalleeF6a CalleeFk6a DeflKitA6aE TrSmallApiF6a DeflKitF6aE. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import DeflBlkApi6aE. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import ZsPtrsZin0S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require FrameA.
Import ListNotations.
Local Open Scope Z_scope.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Definition DEFL_FR6a : Z := 336.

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
  | D_INIT => (waddr! (AddrAS.f_deflate + 0x4e4))
  | D_GZ => (waddr! (AddrAS.f_deflate + 0x8a0))
  | D_EX => (waddr! (AddrAS.f_deflate + 0x10fc))
  | D_EXB => (waddr! (AddrAS.f_deflate + 0x1104))
  | D_HT => (waddr! (AddrAS.f_deflate + 0x14a0))
  | D_NAME => (waddr! (AddrAS.f_deflate + 0x1620))
  | D_COM => (waddr! (AddrAS.f_deflate + 0x1abc))
  | D_HCRC => (waddr! (AddrAS.f_deflate + 0x1f40))
  | D_BLK => (waddr! (AddrAS.f_deflate + 0x2108))
  | D_BLKF => (waddr! (AddrAS.f_deflate + 0x2120))
  | D_TRL => (waddr! (AddrAS.f_deflate + 0x27a8))
  end.

Definition pc_epiA : word := (waddr! (AddrAS.f_deflate + 0x29d0)).

Definition dhdr (g : dstgA) : bool :=
  match g with D_EX | D_EXB | D_HT | D_NAME | D_COM | D_HCRC => true | _ => false end.

Definition d144 (g : dstgA) : bool :=
  match g with D_INIT | D_GZ | D_EX | D_EXB | D_HT | D_NAME | D_COM => true | _ => false end.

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

Definition SPLD (m : word -> option byte) : Prop :=
  cell s6a_segs m (SP + 96) 8 ((strm + 8) / 2 ^ 3 + 2147450880) /\ cell s6a_segs m (SP + 104) 8 (strm + 8)
  /\ cell s6a_segs m (SP + 112) 8 ((S + 76) / 2 ^ 3 + 2147450880) /\ cell s6a_segs m (SP + 120) 8 S
  /\ cell s6a_segs m (SP + 160) 8 flush /\ cell s6a_segs m (SP + 168) 8 ((strm + 24) / 2 ^ 3 + 2147450880)
  /\ cell s6a_segs m (SP + 176) 8 ((S + 8) / 2 ^ 3 + 2147450880) /\ cell s6a_segs m (SP + 184) 8 (S + 8)
  /\ cell s6a_segs m (SP + 192) 8 ((S + 40) / 2 ^ 3 + 2147450880) /\ cell s6a_segs m (SP + 200) 8 (S + 40)
  /\ cell s6a_segs m (SP + 208) 8 (strm + 32) /\ cell s6a_segs m (SP + 216) 8 ((strm + 32) / 2 ^ 3 + 2147450880)
  /\ cell s6a_segs m (SP + 224) 8 strm.

Definition SPLD176 (m : word -> option byte) : Prop :=
  cell s6a_segs m (SP + 152) 8 (S + 56) /\ cell s6a_segs m (SP + 32) 8 (S + 76).

Definition SPLD144 (m : word -> option byte) : Prop := cell s6a_segs m (SP + 144) 8 (strm + 24).

Definition AFD (g : dstgA) (m : word -> option byte) (regs0 : bvmap 5 word) : Prop :=
  AF m /\ FRMSD m regs0 /\ SPLD m /\ ((dhdr g = true -> SPLD176 m) /\ (d144 g = true -> SPLD144 m))
  /\ AHEAPa L RNG st LB m.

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
