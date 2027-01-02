(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface InflateState InflateFast Inftrees.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import ISLayout InflMem InffastModel InffastSafe.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import InffastCtxa. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import IfSpeca. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import IfSpec6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import UbChkA.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Definition fastCa0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.CFG [] [] [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 1%nat] [(addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate_fast + 0x2f4)); (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate_fast + 0xf64))] [].

Definition KREGSa (sp ZP S I0 P0 : Z) (x : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateFast.ffx) (LB LC DC : Z) (regs : bvmap 5 word) : Prop :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw sp /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 20 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 12 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw ZP /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 22 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw S
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 18 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (I0 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateFast.x_last x) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 16 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (P0 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateFast.x_end x)
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 17 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw LC /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 27 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw DC
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 31 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (-1) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 21 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw 2 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 23 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw 63 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 1 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw 31
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 8 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (Z.lxor LC (-1)) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 9 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (Z.lxor DC (-1)).

Definition VREGSa (I0 P0 : Z) (f : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateFast.ffs) (regs : bvmap 5 word) : Prop :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 13 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (I0 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateFast.f_in f) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 19 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (P0 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateFast.f_out f) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 25 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateFast.f_hold f) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 26 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateFast.f_bits f).

 
Definition VREGSLa (I0 P0 : Z) (f : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateFast.ffs) (regs : bvmap 5 word) : Prop :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 13 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (I0 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateFast.f_in f) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 6 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (P0 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateFast.f_out f) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 25 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateFast.f_hold f) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 26 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateFast.f_bits f).

Definition SAVEDa (S P0 WB ZP : Z) (regs0 : bvmap 5 word) (x : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateFast.ffx) : list (Z * nat * Z) :=
  let u := fun k : reg => bv_unsigned (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs0 k) in
  [(264, 8%nat, u 1%bv); (256, 8%nat, u 8%bv); (248, 8%nat, u 9%bv); (240, 8%nat, u 18%bv); (232, 8%nat, u 19%bv); (224, 8%nat, u 20%bv);
   (216, 8%nat, u 21%bv); (208, 8%nat, u 22%bv); (200, 8%nat, u 23%bv); (192, 8%nat, u 24%bv); (184, 8%nat, u 25%bv); (176, 8%nat, u 26%bv);
   (168, 8%nat, u 27%bv);
   (160, 8%nat, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateFast.x_lmask x); (152, 8%nat, 1); (144, 8%nat, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateFast.x_wnext x); (136, 8%nat, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateFast.x_wsize x);
   (128, 8%nat, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of ZP); (120, 8%nat, ZP + 8); (112, 8%nat, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (ZP + 8)); (104, 8%nat, ZP + 24);
   (96, 8%nat, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (ZP + 24)); (88, 8%nat, ZP + 32); (80, 8%nat, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (ZP + 32));
   (72, 8%nat, S + 96); (64, 8%nat, S + 104); (56, 8%nat, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (S + 96)); (48, 8%nat, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (S + 104));
   (40, 8%nat, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateFast.x_dmask x); (32, 8%nat, WB); (24, 8%nat, P0 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateFast.x_beg x); (16, 8%nat, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateFast.x_whave x); (8, 8%nat, S + 7160);
   (0, 8%nat, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateFast.x_wsize x + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateFast.x_wnext x)].

Lemma SAVEDa_ok : forall S P0 WB ZP regs0 x, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.SVok (SAVEDa S P0 WB ZP regs0 x).
Proof.
  intros S P0 WB ZP regs0 x e He. unfold SAVEDa in He. cbv beta zeta in He.
  repeat (destruct He as [<-|He]; [cbn; lia|]). destruct He.
Qed.

 
Lemma wrap32_eqmod : forall z, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.wrap32 z = z mod 2 ^ 32.
Proof. intros z. unfold wrap32. change 4294967295 with (Z.ones 32). apply Z.land_ones. lia. Qed.
 

 
Section TablesA.
Context {mem : word -> option byte} {sp : Z} {ra : word}
        {s : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state} {c : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.icall} {r : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.iregs}
        {ZP S I0 P0 WB : Z}.
Variable C : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.iff_pre OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.IfSpec6a.LFIX6a OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.IfSpec6a.DFIX6a OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.IfSpec6a.ROD6a_LO OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.IfSpec6a.ROD6a_HI OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.IfSpec6a.IMG6a_TOP mem sp ra s c r ZP S I0 P0 WB.

Lemma lc_pos_evenA : 0 < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S.ISLayout.codeptr_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.IfSpec6a.LFIX6a OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.IfSpec6a.DFIX6a S (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_lencode s) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S.ISLayout.codeptr_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.IfSpec6a.LFIX6a OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.IfSpec6a.DFIX6a S (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_lencode s) mod 2 = 0.
Proof.
  pose proof (ifp_S C) as HS. pose proof (proj2 (ifp_align C)) as HalS. pose proof (ifp_r_lencode C) as Hr.
  destruct (is_lencode s) as [ofs| |]; cbn [codeptr_addr]; unfold LFIX6a, DFIX6a.
  - cbn in Hr. split; [lia|]. replace (S + 1384 + 4 * ofs) with (S + 8 * 173 + 4 * ofs) by lia. clear - HalS Hr. Z.to_euclidean_division_equations; lia.
  - split; reflexivity.
  - split; reflexivity.
Qed.
Lemma dc_pos_evenA : 0 < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S.ISLayout.codeptr_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.IfSpec6a.LFIX6a OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.IfSpec6a.DFIX6a S (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_distcode s) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S.ISLayout.codeptr_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.IfSpec6a.LFIX6a OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.IfSpec6a.DFIX6a S (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_distcode s) mod 2 = 0.
Proof.
  pose proof (ifp_S C) as HS. pose proof (proj2 (ifp_align C)) as HalS. pose proof (ifp_r_distcode C) as Hr.
  destruct (is_distcode s) as [ofs| |]; cbn [codeptr_addr]; unfold LFIX6a, DFIX6a.
  - cbn in Hr. split; [lia|]. replace (S + 1384 + 4 * ofs) with (S + 8 * 173 + 4 * ofs) by lia. clear - HalS Hr. Z.to_euclidean_division_equations; lia.
  - split; reflexivity.
  - split; reflexivity.
Qed.
End TablesA.

End FXG.
