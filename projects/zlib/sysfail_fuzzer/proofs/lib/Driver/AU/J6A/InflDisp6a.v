(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6BA Require Import IbFp6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState InflateArms.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6BA Require Import IbLib6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import InflCtx6a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

 


Definition IA_JTAB : Z := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.a_inflate_4.
Definition iajt_pcs : list Z :=
  [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.pca_arm OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.HEAD; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.pca_arm OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.FLAGS; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.pca_arm OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.TIME; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.pca_arm OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.OS; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.pca_arm OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.EXLEN; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.pca_arm OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.EXTRA; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.pca_arm OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.NAME; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.pca_arm OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.COMMENT;
   OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.pca_arm OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.HCRC; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.pca_arm OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.DICTID; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.pca_arm OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.DICT; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.pca_arm OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.TYPE; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.pca_arm OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.TYPEDO; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.pca_arm OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.STORED; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.pca_arm OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.COPY_;
   OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.pca_arm OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.COPY; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.pca_arm OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.TABLE; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.pca_arm OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.LENLENS; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.pca_arm OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.CODELENS; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.pca_arm OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.LEN_; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.pca_arm OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.LEN; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.pca_arm OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.LENEXT;
   OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.pca_arm OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.DIST; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.pca_arm OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.DISTEXT; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.pca_arm OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.MATCH; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.pca_arm OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.LIT; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.pca_arm OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.CHECK; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.pca_arm OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.LENGTH; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.pca_arm OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.DONE; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.pca_arm OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.BAD;
   OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.pca_arm OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.MEM].
Definition iajt_off (k : Z) : Z := nth (Z.to_nat k) iajt_pcs 0 - IA_JTAB.

Lemma iajt_chk : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.RomRead.chk_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs IA_JTAB (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S.InflMem.ctab_byte iajt_off) (4 * 31) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma iajt_cells : forall mem, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6BA.IbCtx6a.roda_clear mem -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs mem IA_JTAB 4 4 31 iajt_off.
Proof.
  intros mem HM. apply (rom_code_cells s6a_segs IA_JTAB iajt_off 31 mem iajt_chk); [| unfold IA_JTAB; lia | unfold IA_JTAB; lia].
  intros x Hx. apply HM. unfold IA_JTAB, RODA_LO, RODA_HI in *. lia.
Qed.

Lemma iajt_read : forall mem (a : Z) k e,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6BA.IbCtx6a.roda_clear mem -> 0 <= k < 31 -> a = IA_JTAB + 4 * k -> e = iajt_off k -> 0 <= e < 2 ^ 31 ->
  exists bs, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.rdn OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs mem (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw a) 4 = Some bs /\ bytes_le_to_Z bs = e.
Proof.
  intros mem a k e HM Hk -> -> Hr. pose proof (iajt_cells mem HM k Hk) as C. unfold cell in C.
  eexists. split; [exact C|]. rewrite bytes_le_Z_to_le by lia. apply Z.mod_small.
  change (8 * Z.of_nat 4) with 32. lia.
Qed.

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap64_32_small by lia; rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap64_small by lia; rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.

Local Ltac dside Hrod :=
  lazymatch goal with
  | |- exists bs, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.rdn OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs ?m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw ?a) 4 = Some bs /\ bytes_le_to_Z bs = ?e =>
      let k := eval vm_compute in ((a - IA_JTAB) / 4) in
      apply (iajt_read m a k e Hrod); [lia | unfold IA_JTAB; lia | vm_compute; reflexivity | lia]
  end.

Definition pca_disp_k : Z := (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate + 0x4e0)).    
Definition iaD1_C : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.CFG [] [] [] [pca_disp_k] [].
Definition iaD_C : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.CFG [] [] [] iajt_pcs [].

 
Definition ia_tmode (m : Z) : Prop := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.HEAD <= m <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.MEM.



Lemma ia_disp_a_p1 : forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (m : Z) (R : bvmap 5 word) (M : word -> option byte) (FA S : Z),
16180 <= m <= 16187 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 9 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw FA -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 15 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (S + 8) ->
  0 < FA < 2 ^ 61 -> FA mod 32 = 0 -> 0 < S < 2 ^ 59 -> S mod 16 = 0 ->
  (S + 12 <= FA + 440 \/ FA + 512 <= S + 8) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 504) 8 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (S + 8)) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M S 7176 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (S + 8) 4 m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 440) 8 (- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.HEAD) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG FA 544 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG S 7176 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (S / 2 ^ 3 + 2147450880) 897 ->
  exists R', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.pca_disp) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw pca_disp_k) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 11 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (m - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.HEAD) /\ (forall q, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in q [10; 11]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' q = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R q).
Proof.
  intros RNG m R M FA S Hm H9 H15 HFA HFAa HS HSa D1 C504 ZS Cm C464 Rf Rs Rsh.
  pose proof (cell_neg8 M _ HEAD C464 ltac:(unfold HEAD; lia)) as C464'.
  pose proof (shz0_cell s6a_segs M S 7176 (S + 8) ltac:(lia) ltac:(lia) ltac:(lia) ZS ltac:(lia)) as Sh8.
  pose proof (shadow_of_range (S + 8) ltac:(lia)) as R8. unfold SHB in R8.
  unfold pca_disp, pca_disp_k. symex_pc_lit.
  assert (Hm' : m = 16180 \/ m = 16181 \/ m = 16182 \/ m = 16183 \/ m = 16184 \/ m = 16185 \/ m = 16186 \/ m = 16187) by lia.
  clear Hm.
  repeat (destruct Hm' as [-> | Hm']); [.. | subst m].
  8: lazymatch goal with
       | Cm : cell _ _ _ 4 ?m |- _ =>
           symexF s6a_segs iaD1_C 20%nat [true]
             [RVal (EVar 34%nat); RVal (ELit 0); RVal (ELit m); RVal (ELit (2 ^ 64 - HEAD))]
             [(9, EVar 32%nat); (15, EVar 33%nat)]
             [(32%nat, 2 ^ 62); (33%nat, 2 ^ 62); (34%nat, 2 ^ 60)]
             NoRegions [FA; S + 8; shadow_of (S + 8)] NoVals F0 F0' RNG
             (mkst R (zw (addr! (AddrAUS.f_inflate + 0x4c4))) M s6a_rom) R' HR Hfr Hms
       end.
  7: lazymatch goal with
       | Cm : cell _ _ _ 4 ?m |- _ =>
           symexF s6a_segs iaD1_C 20%nat [true]
             [RVal (EVar 34%nat); RVal (ELit 0); RVal (ELit m); RVal (ELit (2 ^ 64 - HEAD))]
             [(9, EVar 32%nat); (15, EVar 33%nat)]
             [(32%nat, 2 ^ 62); (33%nat, 2 ^ 62); (34%nat, 2 ^ 60)]
             NoRegions [FA; S + 8; shadow_of (S + 8)] NoVals F0 F0' RNG
             (mkst R (zw (addr! (AddrAUS.f_inflate + 0x4c4))) M s6a_rom) R' HR Hfr Hms
       end.
  6: lazymatch goal with
       | Cm : cell _ _ _ 4 ?m |- _ =>
           symexF s6a_segs iaD1_C 20%nat [true]
             [RVal (EVar 34%nat); RVal (ELit 0); RVal (ELit m); RVal (ELit (2 ^ 64 - HEAD))]
             [(9, EVar 32%nat); (15, EVar 33%nat)]
             [(32%nat, 2 ^ 62); (33%nat, 2 ^ 62); (34%nat, 2 ^ 60)]
             NoRegions [FA; S + 8; shadow_of (S + 8)] NoVals F0 F0' RNG
             (mkst R (zw (addr! (AddrAUS.f_inflate + 0x4c4))) M s6a_rom) R' HR Hfr Hms
       end.
  5: lazymatch goal with
       | Cm : cell _ _ _ 4 ?m |- _ =>
           symexF s6a_segs iaD1_C 20%nat [true]
             [RVal (EVar 34%nat); RVal (ELit 0); RVal (ELit m); RVal (ELit (2 ^ 64 - HEAD))]
             [(9, EVar 32%nat); (15, EVar 33%nat)]
             [(32%nat, 2 ^ 62); (33%nat, 2 ^ 62); (34%nat, 2 ^ 60)]
             NoRegions [FA; S + 8; shadow_of (S + 8)] NoVals F0 F0' RNG
             (mkst R (zw (addr! (AddrAUS.f_inflate + 0x4c4))) M s6a_rom) R' HR Hfr Hms
       end.
  4: lazymatch goal with
       | Cm : cell _ _ _ 4 ?m |- _ =>
           symexF s6a_segs iaD1_C 20%nat [true]
             [RVal (EVar 34%nat); RVal (ELit 0); RVal (ELit m); RVal (ELit (2 ^ 64 - HEAD))]
             [(9, EVar 32%nat); (15, EVar 33%nat)]
             [(32%nat, 2 ^ 62); (33%nat, 2 ^ 62); (34%nat, 2 ^ 60)]
             NoRegions [FA; S + 8; shadow_of (S + 8)] NoVals F0 F0' RNG
             (mkst R (zw (addr! (AddrAUS.f_inflate + 0x4c4))) M s6a_rom) R' HR Hfr Hms
       end.
  3: lazymatch goal with
       | Cm : cell _ _ _ 4 ?m |- _ =>
           symexF s6a_segs iaD1_C 20%nat [true]
             [RVal (EVar 34%nat); RVal (ELit 0); RVal (ELit m); RVal (ELit (2 ^ 64 - HEAD))]
             [(9, EVar 32%nat); (15, EVar 33%nat)]
             [(32%nat, 2 ^ 62); (33%nat, 2 ^ 62); (34%nat, 2 ^ 60)]
             NoRegions [FA; S + 8; shadow_of (S + 8)] NoVals F0 F0' RNG
             (mkst R (zw (addr! (AddrAUS.f_inflate + 0x4c4))) M s6a_rom) R' HR Hfr Hms
       end.
  2: lazymatch goal with
       | Cm : cell _ _ _ 4 ?m |- _ =>
           symexF s6a_segs iaD1_C 20%nat [true]
             [RVal (EVar 34%nat); RVal (ELit 0); RVal (ELit m); RVal (ELit (2 ^ 64 - HEAD))]
             [(9, EVar 32%nat); (15, EVar 33%nat)]
             [(32%nat, 2 ^ 62); (33%nat, 2 ^ 62); (34%nat, 2 ^ 60)]
             NoRegions [FA; S + 8; shadow_of (S + 8)] NoVals F0 F0' RNG
             (mkst R (zw (addr! (AddrAUS.f_inflate + 0x4c4))) M s6a_rom) R' HR Hfr Hms
       end.
  1: lazymatch goal with
       | Cm : cell _ _ _ 4 ?m |- _ =>
           symexF s6a_segs iaD1_C 20%nat [true]
             [RVal (EVar 34%nat); RVal (ELit 0); RVal (ELit m); RVal (ELit (2 ^ 64 - HEAD))]
             [(9, EVar 32%nat); (15, EVar 33%nat)]
             [(32%nat, 2 ^ 62); (33%nat, 2 ^ 62); (34%nat, 2 ^ 60)]
             NoRegions [FA; S + 8; shadow_of (S + 8)] NoVals F0 F0' RNG
             (mkst R (zw (addr! (AddrAUS.f_inflate + 0x4c4))) M s6a_rom) R' HR Hfr Hms
       end.
  all: try sh_rd.
  all: try sh_sep.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-IADISPA" G end.
  all: exists R'; split; [symex_pc_lit; exact Hms|].
  all: split; [symex_reg HR (11%bv : reg) as A; rewrite A; apply bv_eq; vm_compute; reflexivity|].
  all: first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

Lemma ia_disp_a_p2 : forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (m : Z) (R : bvmap 5 word) (M : word -> option byte) (FA S : Z),
16188 <= m <= 16195 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 9 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw FA -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 15 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (S + 8) ->
  0 < FA < 2 ^ 61 -> FA mod 32 = 0 -> 0 < S < 2 ^ 59 -> S mod 16 = 0 ->
  (S + 12 <= FA + 440 \/ FA + 512 <= S + 8) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 504) 8 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (S + 8)) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M S 7176 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (S + 8) 4 m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 440) 8 (- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.HEAD) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG FA 544 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG S 7176 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (S / 2 ^ 3 + 2147450880) 897 ->
  exists R', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.pca_disp) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw pca_disp_k) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 11 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (m - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.HEAD) /\ (forall q, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in q [10; 11]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' q = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R q).
Proof.
  intros RNG m R M FA S Hm H9 H15 HFA HFAa HS HSa D1 C504 ZS Cm C464 Rf Rs Rsh.
  pose proof (cell_neg8 M _ HEAD C464 ltac:(unfold HEAD; lia)) as C464'.
  pose proof (shz0_cell s6a_segs M S 7176 (S + 8) ltac:(lia) ltac:(lia) ltac:(lia) ZS ltac:(lia)) as Sh8.
  pose proof (shadow_of_range (S + 8) ltac:(lia)) as R8. unfold SHB in R8.
  unfold pca_disp, pca_disp_k. symex_pc_lit.
  assert (Hm' : m = 16188 \/ m = 16189 \/ m = 16190 \/ m = 16191 \/ m = 16192 \/ m = 16193 \/ m = 16194 \/ m = 16195) by lia.
  clear Hm.
  repeat (destruct Hm' as [-> | Hm']); [.. | subst m].
  8: lazymatch goal with
       | Cm : cell _ _ _ 4 ?m |- _ =>
           symexF s6a_segs iaD1_C 20%nat [true]
             [RVal (EVar 34%nat); RVal (ELit 0); RVal (ELit m); RVal (ELit (2 ^ 64 - HEAD))]
             [(9, EVar 32%nat); (15, EVar 33%nat)]
             [(32%nat, 2 ^ 62); (33%nat, 2 ^ 62); (34%nat, 2 ^ 60)]
             NoRegions [FA; S + 8; shadow_of (S + 8)] NoVals F0 F0' RNG
             (mkst R (zw (addr! (AddrAUS.f_inflate + 0x4c4))) M s6a_rom) R' HR Hfr Hms
       end.
  7: lazymatch goal with
       | Cm : cell _ _ _ 4 ?m |- _ =>
           symexF s6a_segs iaD1_C 20%nat [true]
             [RVal (EVar 34%nat); RVal (ELit 0); RVal (ELit m); RVal (ELit (2 ^ 64 - HEAD))]
             [(9, EVar 32%nat); (15, EVar 33%nat)]
             [(32%nat, 2 ^ 62); (33%nat, 2 ^ 62); (34%nat, 2 ^ 60)]
             NoRegions [FA; S + 8; shadow_of (S + 8)] NoVals F0 F0' RNG
             (mkst R (zw (addr! (AddrAUS.f_inflate + 0x4c4))) M s6a_rom) R' HR Hfr Hms
       end.
  6: lazymatch goal with
       | Cm : cell _ _ _ 4 ?m |- _ =>
           symexF s6a_segs iaD1_C 20%nat [true]
             [RVal (EVar 34%nat); RVal (ELit 0); RVal (ELit m); RVal (ELit (2 ^ 64 - HEAD))]
             [(9, EVar 32%nat); (15, EVar 33%nat)]
             [(32%nat, 2 ^ 62); (33%nat, 2 ^ 62); (34%nat, 2 ^ 60)]
             NoRegions [FA; S + 8; shadow_of (S + 8)] NoVals F0 F0' RNG
             (mkst R (zw (addr! (AddrAUS.f_inflate + 0x4c4))) M s6a_rom) R' HR Hfr Hms
       end.
  5: lazymatch goal with
       | Cm : cell _ _ _ 4 ?m |- _ =>
           symexF s6a_segs iaD1_C 20%nat [true]
             [RVal (EVar 34%nat); RVal (ELit 0); RVal (ELit m); RVal (ELit (2 ^ 64 - HEAD))]
             [(9, EVar 32%nat); (15, EVar 33%nat)]
             [(32%nat, 2 ^ 62); (33%nat, 2 ^ 62); (34%nat, 2 ^ 60)]
             NoRegions [FA; S + 8; shadow_of (S + 8)] NoVals F0 F0' RNG
             (mkst R (zw (addr! (AddrAUS.f_inflate + 0x4c4))) M s6a_rom) R' HR Hfr Hms
       end.
  4: lazymatch goal with
       | Cm : cell _ _ _ 4 ?m |- _ =>
           symexF s6a_segs iaD1_C 20%nat [true]
             [RVal (EVar 34%nat); RVal (ELit 0); RVal (ELit m); RVal (ELit (2 ^ 64 - HEAD))]
             [(9, EVar 32%nat); (15, EVar 33%nat)]
             [(32%nat, 2 ^ 62); (33%nat, 2 ^ 62); (34%nat, 2 ^ 60)]
             NoRegions [FA; S + 8; shadow_of (S + 8)] NoVals F0 F0' RNG
             (mkst R (zw (addr! (AddrAUS.f_inflate + 0x4c4))) M s6a_rom) R' HR Hfr Hms
       end.
  3: lazymatch goal with
       | Cm : cell _ _ _ 4 ?m |- _ =>
           symexF s6a_segs iaD1_C 20%nat [true]
             [RVal (EVar 34%nat); RVal (ELit 0); RVal (ELit m); RVal (ELit (2 ^ 64 - HEAD))]
             [(9, EVar 32%nat); (15, EVar 33%nat)]
             [(32%nat, 2 ^ 62); (33%nat, 2 ^ 62); (34%nat, 2 ^ 60)]
             NoRegions [FA; S + 8; shadow_of (S + 8)] NoVals F0 F0' RNG
             (mkst R (zw (addr! (AddrAUS.f_inflate + 0x4c4))) M s6a_rom) R' HR Hfr Hms
       end.
  2: lazymatch goal with
       | Cm : cell _ _ _ 4 ?m |- _ =>
           symexF s6a_segs iaD1_C 20%nat [true]
             [RVal (EVar 34%nat); RVal (ELit 0); RVal (ELit m); RVal (ELit (2 ^ 64 - HEAD))]
             [(9, EVar 32%nat); (15, EVar 33%nat)]
             [(32%nat, 2 ^ 62); (33%nat, 2 ^ 62); (34%nat, 2 ^ 60)]
             NoRegions [FA; S + 8; shadow_of (S + 8)] NoVals F0 F0' RNG
             (mkst R (zw (addr! (AddrAUS.f_inflate + 0x4c4))) M s6a_rom) R' HR Hfr Hms
       end.
  1: lazymatch goal with
       | Cm : cell _ _ _ 4 ?m |- _ =>
           symexF s6a_segs iaD1_C 20%nat [true]
             [RVal (EVar 34%nat); RVal (ELit 0); RVal (ELit m); RVal (ELit (2 ^ 64 - HEAD))]
             [(9, EVar 32%nat); (15, EVar 33%nat)]
             [(32%nat, 2 ^ 62); (33%nat, 2 ^ 62); (34%nat, 2 ^ 60)]
             NoRegions [FA; S + 8; shadow_of (S + 8)] NoVals F0 F0' RNG
             (mkst R (zw (addr! (AddrAUS.f_inflate + 0x4c4))) M s6a_rom) R' HR Hfr Hms
       end.
  all: try sh_rd.
  all: try sh_sep.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-IADISPA" G end.
  all: exists R'; split; [symex_pc_lit; exact Hms|].
  all: split; [symex_reg HR (11%bv : reg) as A; rewrite A; apply bv_eq; vm_compute; reflexivity|].
  all: first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

Lemma ia_disp_a_p3 : forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (m : Z) (R : bvmap 5 word) (M : word -> option byte) (FA S : Z),
16196 <= m <= 16203 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 9 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw FA -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 15 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (S + 8) ->
  0 < FA < 2 ^ 61 -> FA mod 32 = 0 -> 0 < S < 2 ^ 59 -> S mod 16 = 0 ->
  (S + 12 <= FA + 440 \/ FA + 512 <= S + 8) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 504) 8 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (S + 8)) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M S 7176 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (S + 8) 4 m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 440) 8 (- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.HEAD) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG FA 544 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG S 7176 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (S / 2 ^ 3 + 2147450880) 897 ->
  exists R', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.pca_disp) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw pca_disp_k) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 11 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (m - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.HEAD) /\ (forall q, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in q [10; 11]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' q = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R q).
Proof.
  intros RNG m R M FA S Hm H9 H15 HFA HFAa HS HSa D1 C504 ZS Cm C464 Rf Rs Rsh.
  pose proof (cell_neg8 M _ HEAD C464 ltac:(unfold HEAD; lia)) as C464'.
  pose proof (shz0_cell s6a_segs M S 7176 (S + 8) ltac:(lia) ltac:(lia) ltac:(lia) ZS ltac:(lia)) as Sh8.
  pose proof (shadow_of_range (S + 8) ltac:(lia)) as R8. unfold SHB in R8.
  unfold pca_disp, pca_disp_k. symex_pc_lit.
  assert (Hm' : m = 16196 \/ m = 16197 \/ m = 16198 \/ m = 16199 \/ m = 16200 \/ m = 16201 \/ m = 16202 \/ m = 16203) by lia.
  clear Hm.
  repeat (destruct Hm' as [-> | Hm']); [.. | subst m].
  8: lazymatch goal with
       | Cm : cell _ _ _ 4 ?m |- _ =>
           symexF s6a_segs iaD1_C 20%nat [true]
             [RVal (EVar 34%nat); RVal (ELit 0); RVal (ELit m); RVal (ELit (2 ^ 64 - HEAD))]
             [(9, EVar 32%nat); (15, EVar 33%nat)]
             [(32%nat, 2 ^ 62); (33%nat, 2 ^ 62); (34%nat, 2 ^ 60)]
             NoRegions [FA; S + 8; shadow_of (S + 8)] NoVals F0 F0' RNG
             (mkst R (zw (addr! (AddrAUS.f_inflate + 0x4c4))) M s6a_rom) R' HR Hfr Hms
       end.
  7: lazymatch goal with
       | Cm : cell _ _ _ 4 ?m |- _ =>
           symexF s6a_segs iaD1_C 20%nat [true]
             [RVal (EVar 34%nat); RVal (ELit 0); RVal (ELit m); RVal (ELit (2 ^ 64 - HEAD))]
             [(9, EVar 32%nat); (15, EVar 33%nat)]
             [(32%nat, 2 ^ 62); (33%nat, 2 ^ 62); (34%nat, 2 ^ 60)]
             NoRegions [FA; S + 8; shadow_of (S + 8)] NoVals F0 F0' RNG
             (mkst R (zw (addr! (AddrAUS.f_inflate + 0x4c4))) M s6a_rom) R' HR Hfr Hms
       end.
  6: lazymatch goal with
       | Cm : cell _ _ _ 4 ?m |- _ =>
           symexF s6a_segs iaD1_C 20%nat [true]
             [RVal (EVar 34%nat); RVal (ELit 0); RVal (ELit m); RVal (ELit (2 ^ 64 - HEAD))]
             [(9, EVar 32%nat); (15, EVar 33%nat)]
             [(32%nat, 2 ^ 62); (33%nat, 2 ^ 62); (34%nat, 2 ^ 60)]
             NoRegions [FA; S + 8; shadow_of (S + 8)] NoVals F0 F0' RNG
             (mkst R (zw (addr! (AddrAUS.f_inflate + 0x4c4))) M s6a_rom) R' HR Hfr Hms
       end.
  5: lazymatch goal with
       | Cm : cell _ _ _ 4 ?m |- _ =>
           symexF s6a_segs iaD1_C 20%nat [true]
             [RVal (EVar 34%nat); RVal (ELit 0); RVal (ELit m); RVal (ELit (2 ^ 64 - HEAD))]
             [(9, EVar 32%nat); (15, EVar 33%nat)]
             [(32%nat, 2 ^ 62); (33%nat, 2 ^ 62); (34%nat, 2 ^ 60)]
             NoRegions [FA; S + 8; shadow_of (S + 8)] NoVals F0 F0' RNG
             (mkst R (zw (addr! (AddrAUS.f_inflate + 0x4c4))) M s6a_rom) R' HR Hfr Hms
       end.
  4: lazymatch goal with
       | Cm : cell _ _ _ 4 ?m |- _ =>
           symexF s6a_segs iaD1_C 20%nat [true]
             [RVal (EVar 34%nat); RVal (ELit 0); RVal (ELit m); RVal (ELit (2 ^ 64 - HEAD))]
             [(9, EVar 32%nat); (15, EVar 33%nat)]
             [(32%nat, 2 ^ 62); (33%nat, 2 ^ 62); (34%nat, 2 ^ 60)]
             NoRegions [FA; S + 8; shadow_of (S + 8)] NoVals F0 F0' RNG
             (mkst R (zw (addr! (AddrAUS.f_inflate + 0x4c4))) M s6a_rom) R' HR Hfr Hms
       end.
  3: lazymatch goal with
       | Cm : cell _ _ _ 4 ?m |- _ =>
           symexF s6a_segs iaD1_C 20%nat [true]
             [RVal (EVar 34%nat); RVal (ELit 0); RVal (ELit m); RVal (ELit (2 ^ 64 - HEAD))]
             [(9, EVar 32%nat); (15, EVar 33%nat)]
             [(32%nat, 2 ^ 62); (33%nat, 2 ^ 62); (34%nat, 2 ^ 60)]
             NoRegions [FA; S + 8; shadow_of (S + 8)] NoVals F0 F0' RNG
             (mkst R (zw (addr! (AddrAUS.f_inflate + 0x4c4))) M s6a_rom) R' HR Hfr Hms
       end.
  2: lazymatch goal with
       | Cm : cell _ _ _ 4 ?m |- _ =>
           symexF s6a_segs iaD1_C 20%nat [true]
             [RVal (EVar 34%nat); RVal (ELit 0); RVal (ELit m); RVal (ELit (2 ^ 64 - HEAD))]
             [(9, EVar 32%nat); (15, EVar 33%nat)]
             [(32%nat, 2 ^ 62); (33%nat, 2 ^ 62); (34%nat, 2 ^ 60)]
             NoRegions [FA; S + 8; shadow_of (S + 8)] NoVals F0 F0' RNG
             (mkst R (zw (addr! (AddrAUS.f_inflate + 0x4c4))) M s6a_rom) R' HR Hfr Hms
       end.
  1: lazymatch goal with
       | Cm : cell _ _ _ 4 ?m |- _ =>
           symexF s6a_segs iaD1_C 20%nat [true]
             [RVal (EVar 34%nat); RVal (ELit 0); RVal (ELit m); RVal (ELit (2 ^ 64 - HEAD))]
             [(9, EVar 32%nat); (15, EVar 33%nat)]
             [(32%nat, 2 ^ 62); (33%nat, 2 ^ 62); (34%nat, 2 ^ 60)]
             NoRegions [FA; S + 8; shadow_of (S + 8)] NoVals F0 F0' RNG
             (mkst R (zw (addr! (AddrAUS.f_inflate + 0x4c4))) M s6a_rom) R' HR Hfr Hms
       end.
  all: try sh_rd.
  all: try sh_sep.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-IADISPA" G end.
  all: exists R'; split; [symex_pc_lit; exact Hms|].
  all: split; [symex_reg HR (11%bv : reg) as A; rewrite A; apply bv_eq; vm_compute; reflexivity|].
  all: first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

Lemma ia_disp_a_p4 : forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (m : Z) (R : bvmap 5 word) (M : word -> option byte) (FA S : Z),
16204 <= m <= 16210 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 9 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw FA -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 15 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (S + 8) ->
  0 < FA < 2 ^ 61 -> FA mod 32 = 0 -> 0 < S < 2 ^ 59 -> S mod 16 = 0 ->
  (S + 12 <= FA + 440 \/ FA + 512 <= S + 8) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 504) 8 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (S + 8)) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M S 7176 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (S + 8) 4 m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 440) 8 (- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.HEAD) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG FA 544 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG S 7176 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (S / 2 ^ 3 + 2147450880) 897 ->
  exists R', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.pca_disp) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw pca_disp_k) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 11 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (m - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.HEAD) /\ (forall q, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in q [10; 11]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' q = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R q).
Proof.
  intros RNG m R M FA S Hm H9 H15 HFA HFAa HS HSa D1 C504 ZS Cm C464 Rf Rs Rsh.
  pose proof (cell_neg8 M _ HEAD C464 ltac:(unfold HEAD; lia)) as C464'.
  pose proof (shz0_cell s6a_segs M S 7176 (S + 8) ltac:(lia) ltac:(lia) ltac:(lia) ZS ltac:(lia)) as Sh8.
  pose proof (shadow_of_range (S + 8) ltac:(lia)) as R8. unfold SHB in R8.
  unfold pca_disp, pca_disp_k. symex_pc_lit.
  assert (Hm' : m = 16204 \/ m = 16205 \/ m = 16206 \/ m = 16207 \/ m = 16208 \/ m = 16209 \/ m = 16210) by lia.
  clear Hm.
  repeat (destruct Hm' as [-> | Hm']); [.. | subst m].
  7: lazymatch goal with
       | Cm : cell _ _ _ 4 ?m |- _ =>
           symexF s6a_segs iaD1_C 20%nat [true]
             [RVal (EVar 34%nat); RVal (ELit 0); RVal (ELit m); RVal (ELit (2 ^ 64 - HEAD))]
             [(9, EVar 32%nat); (15, EVar 33%nat)]
             [(32%nat, 2 ^ 62); (33%nat, 2 ^ 62); (34%nat, 2 ^ 60)]
             NoRegions [FA; S + 8; shadow_of (S + 8)] NoVals F0 F0' RNG
             (mkst R (zw (addr! (AddrAUS.f_inflate + 0x4c4))) M s6a_rom) R' HR Hfr Hms
       end.
  6: lazymatch goal with
       | Cm : cell _ _ _ 4 ?m |- _ =>
           symexF s6a_segs iaD1_C 20%nat [true]
             [RVal (EVar 34%nat); RVal (ELit 0); RVal (ELit m); RVal (ELit (2 ^ 64 - HEAD))]
             [(9, EVar 32%nat); (15, EVar 33%nat)]
             [(32%nat, 2 ^ 62); (33%nat, 2 ^ 62); (34%nat, 2 ^ 60)]
             NoRegions [FA; S + 8; shadow_of (S + 8)] NoVals F0 F0' RNG
             (mkst R (zw (addr! (AddrAUS.f_inflate + 0x4c4))) M s6a_rom) R' HR Hfr Hms
       end.
  5: lazymatch goal with
       | Cm : cell _ _ _ 4 ?m |- _ =>
           symexF s6a_segs iaD1_C 20%nat [true]
             [RVal (EVar 34%nat); RVal (ELit 0); RVal (ELit m); RVal (ELit (2 ^ 64 - HEAD))]
             [(9, EVar 32%nat); (15, EVar 33%nat)]
             [(32%nat, 2 ^ 62); (33%nat, 2 ^ 62); (34%nat, 2 ^ 60)]
             NoRegions [FA; S + 8; shadow_of (S + 8)] NoVals F0 F0' RNG
             (mkst R (zw (addr! (AddrAUS.f_inflate + 0x4c4))) M s6a_rom) R' HR Hfr Hms
       end.
  4: lazymatch goal with
       | Cm : cell _ _ _ 4 ?m |- _ =>
           symexF s6a_segs iaD1_C 20%nat [true]
             [RVal (EVar 34%nat); RVal (ELit 0); RVal (ELit m); RVal (ELit (2 ^ 64 - HEAD))]
             [(9, EVar 32%nat); (15, EVar 33%nat)]
             [(32%nat, 2 ^ 62); (33%nat, 2 ^ 62); (34%nat, 2 ^ 60)]
             NoRegions [FA; S + 8; shadow_of (S + 8)] NoVals F0 F0' RNG
             (mkst R (zw (addr! (AddrAUS.f_inflate + 0x4c4))) M s6a_rom) R' HR Hfr Hms
       end.
  3: lazymatch goal with
       | Cm : cell _ _ _ 4 ?m |- _ =>
           symexF s6a_segs iaD1_C 20%nat [true]
             [RVal (EVar 34%nat); RVal (ELit 0); RVal (ELit m); RVal (ELit (2 ^ 64 - HEAD))]
             [(9, EVar 32%nat); (15, EVar 33%nat)]
             [(32%nat, 2 ^ 62); (33%nat, 2 ^ 62); (34%nat, 2 ^ 60)]
             NoRegions [FA; S + 8; shadow_of (S + 8)] NoVals F0 F0' RNG
             (mkst R (zw (addr! (AddrAUS.f_inflate + 0x4c4))) M s6a_rom) R' HR Hfr Hms
       end.
  2: lazymatch goal with
       | Cm : cell _ _ _ 4 ?m |- _ =>
           symexF s6a_segs iaD1_C 20%nat [true]
             [RVal (EVar 34%nat); RVal (ELit 0); RVal (ELit m); RVal (ELit (2 ^ 64 - HEAD))]
             [(9, EVar 32%nat); (15, EVar 33%nat)]
             [(32%nat, 2 ^ 62); (33%nat, 2 ^ 62); (34%nat, 2 ^ 60)]
             NoRegions [FA; S + 8; shadow_of (S + 8)] NoVals F0 F0' RNG
             (mkst R (zw (addr! (AddrAUS.f_inflate + 0x4c4))) M s6a_rom) R' HR Hfr Hms
       end.
  1: lazymatch goal with
       | Cm : cell _ _ _ 4 ?m |- _ =>
           symexF s6a_segs iaD1_C 20%nat [true]
             [RVal (EVar 34%nat); RVal (ELit 0); RVal (ELit m); RVal (ELit (2 ^ 64 - HEAD))]
             [(9, EVar 32%nat); (15, EVar 33%nat)]
             [(32%nat, 2 ^ 62); (33%nat, 2 ^ 62); (34%nat, 2 ^ 60)]
             NoRegions [FA; S + 8; shadow_of (S + 8)] NoVals F0 F0' RNG
             (mkst R (zw (addr! (AddrAUS.f_inflate + 0x4c4))) M s6a_rom) R' HR Hfr Hms
       end.
  all: try sh_rd.
  all: try sh_sep.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-IADISPA" G end.
  all: exists R'; split; [symex_pc_lit; exact Hms|].
  all: split; [symex_reg HR (11%bv : reg) as A; rewrite A; apply bv_eq; vm_compute; reflexivity|].
  all: first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

Lemma ia_disp_a : forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (m : Z) (R : bvmap 5 word) (M : word -> option byte) (FA S : Z),
  ia_tmode m ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 9 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw FA -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 15 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (S + 8) ->
  0 < FA < 2 ^ 61 -> FA mod 32 = 0 -> 0 < S < 2 ^ 59 -> S mod 16 = 0 ->
  (S + 12 <= FA + 440 \/ FA + 512 <= S + 8) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 504) 8 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (S + 8)) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M S 7176 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (S + 8) 4 m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 440) 8 (- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.HEAD) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG FA 544 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG S 7176 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (S / 2 ^ 3 + 2147450880) 897 ->
  exists R', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.pca_disp) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw pca_disp_k) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 11 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (m - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.HEAD) /\ (forall q, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in q [10; 11]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' q = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R q).
Proof.
  intros RNG m R M FA S Hm. unfold ia_tmode, HEAD, MEM in Hm.
  destruct (Z_lt_le_dec m 16188) as [Q1|Q1]; [exact (ia_disp_a_p1 RNG m R M FA S ltac:(lia))|].
  destruct (Z_lt_le_dec m 16196) as [Q2|Q2]; [exact (ia_disp_a_p2 RNG m R M FA S ltac:(lia))|].
  destruct (Z_lt_le_dec m 16204) as [Q3|Q3]; [exact (ia_disp_a_p3 RNG m R M FA S ltac:(lia))|].
  exact (ia_disp_a_p4 RNG m R M FA S ltac:(lia)).
Qed.





Lemma ia_disp_b_p1 : forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (k : Z) (R : bvmap 5 word) (M : word -> option byte) (FA S : Z),
0 <= k <= 7 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6BA.IbCtx6a.roda_clear M -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 9 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw FA -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 11 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw k ->
  0 < FA < 2 ^ 61 -> 0 < S < 2 ^ 61 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 528) 8 (S + 56) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 520) 8 (S + 108) ->
  (forall x : word, FA + 512 <= bv_unsigned x < FA + 520 -> M x <> None) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG FA 544 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
  exists R', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw pca_disp_k) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
                   (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.pca_arm (k + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.HEAD)))
                         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes M (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (FA + 512)) (Z_to_le_bytes 8 ((S + 108) / 2 ^ 3)))
                         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 26 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (-3) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (Z.shiftr (S + 108) 3) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 29 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (Z.shiftr (S + 56) 3)
    /\ (forall q, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in q [10; 11; 12; 26; 29]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' q = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R q).
Proof.
  intros RNG k R M FA S Hk Hrod H9 H11 HFA HS C528 C520 WF Rf Rimg.
  unfold pca_disp_k.
  assert (Hk' : k = 0 \/ k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5 \/ k = 6 \/ k = 7) by lia.
  clear Hk.
  repeat (destruct Hk' as [-> | Hk']); [.. | subst k].
  8: lazymatch type of H11 with
       | getr _ _ = zw ?k =>
           let e := eval vm_compute in (iajt_off k) in
           symexF s6a_segs iaD_C 30%nat [true] [RVal (ELit e); RVal (EVar 33%nat); RVal (EVar 34%nat)]
             [(9, EVar 32%nat); (11, ELit k)]
             [(32%nat, 2 ^ 62); (33%nat, 2 ^ 62); (34%nat, 2 ^ 62)]
             NoRegions [FA; S + 56; S + 108] NoVals F0 F0' RNG
             (mkst R (zw (addr! (AddrAUS.f_inflate + 0x4e0))) M s6a_rom) R' HR Hfr Hms
       end.
  7: lazymatch type of H11 with
       | getr _ _ = zw ?k =>
           let e := eval vm_compute in (iajt_off k) in
           symexF s6a_segs iaD_C 30%nat [true] [RVal (ELit e); RVal (EVar 33%nat); RVal (EVar 34%nat)]
             [(9, EVar 32%nat); (11, ELit k)]
             [(32%nat, 2 ^ 62); (33%nat, 2 ^ 62); (34%nat, 2 ^ 62)]
             NoRegions [FA; S + 56; S + 108] NoVals F0 F0' RNG
             (mkst R (zw (addr! (AddrAUS.f_inflate + 0x4e0))) M s6a_rom) R' HR Hfr Hms
       end.
  6: lazymatch type of H11 with
       | getr _ _ = zw ?k =>
           let e := eval vm_compute in (iajt_off k) in
           symexF s6a_segs iaD_C 30%nat [true] [RVal (ELit e); RVal (EVar 33%nat); RVal (EVar 34%nat)]
             [(9, EVar 32%nat); (11, ELit k)]
             [(32%nat, 2 ^ 62); (33%nat, 2 ^ 62); (34%nat, 2 ^ 62)]
             NoRegions [FA; S + 56; S + 108] NoVals F0 F0' RNG
             (mkst R (zw (addr! (AddrAUS.f_inflate + 0x4e0))) M s6a_rom) R' HR Hfr Hms
       end.
  5: lazymatch type of H11 with
       | getr _ _ = zw ?k =>
           let e := eval vm_compute in (iajt_off k) in
           symexF s6a_segs iaD_C 30%nat [true] [RVal (ELit e); RVal (EVar 33%nat); RVal (EVar 34%nat)]
             [(9, EVar 32%nat); (11, ELit k)]
             [(32%nat, 2 ^ 62); (33%nat, 2 ^ 62); (34%nat, 2 ^ 62)]
             NoRegions [FA; S + 56; S + 108] NoVals F0 F0' RNG
             (mkst R (zw (addr! (AddrAUS.f_inflate + 0x4e0))) M s6a_rom) R' HR Hfr Hms
       end.
  4: lazymatch type of H11 with
       | getr _ _ = zw ?k =>
           let e := eval vm_compute in (iajt_off k) in
           symexF s6a_segs iaD_C 30%nat [true] [RVal (ELit e); RVal (EVar 33%nat); RVal (EVar 34%nat)]
             [(9, EVar 32%nat); (11, ELit k)]
             [(32%nat, 2 ^ 62); (33%nat, 2 ^ 62); (34%nat, 2 ^ 62)]
             NoRegions [FA; S + 56; S + 108] NoVals F0 F0' RNG
             (mkst R (zw (addr! (AddrAUS.f_inflate + 0x4e0))) M s6a_rom) R' HR Hfr Hms
       end.
  3: lazymatch type of H11 with
       | getr _ _ = zw ?k =>
           let e := eval vm_compute in (iajt_off k) in
           symexF s6a_segs iaD_C 30%nat [true] [RVal (ELit e); RVal (EVar 33%nat); RVal (EVar 34%nat)]
             [(9, EVar 32%nat); (11, ELit k)]
             [(32%nat, 2 ^ 62); (33%nat, 2 ^ 62); (34%nat, 2 ^ 62)]
             NoRegions [FA; S + 56; S + 108] NoVals F0 F0' RNG
             (mkst R (zw (addr! (AddrAUS.f_inflate + 0x4e0))) M s6a_rom) R' HR Hfr Hms
       end.
  2: lazymatch type of H11 with
       | getr _ _ = zw ?k =>
           let e := eval vm_compute in (iajt_off k) in
           symexF s6a_segs iaD_C 30%nat [true] [RVal (ELit e); RVal (EVar 33%nat); RVal (EVar 34%nat)]
             [(9, EVar 32%nat); (11, ELit k)]
             [(32%nat, 2 ^ 62); (33%nat, 2 ^ 62); (34%nat, 2 ^ 62)]
             NoRegions [FA; S + 56; S + 108] NoVals F0 F0' RNG
             (mkst R (zw (addr! (AddrAUS.f_inflate + 0x4e0))) M s6a_rom) R' HR Hfr Hms
       end.
  1: lazymatch type of H11 with
       | getr _ _ = zw ?k =>
           let e := eval vm_compute in (iajt_off k) in
           symexF s6a_segs iaD_C 30%nat [true] [RVal (ELit e); RVal (EVar 33%nat); RVal (EVar 34%nat)]
             [(9, EVar 32%nat); (11, ELit k)]
             [(32%nat, 2 ^ 62); (33%nat, 2 ^ 62); (34%nat, 2 ^ 62)]
             NoRegions [FA; S + 56; S + 108] NoVals F0 F0' RNG
             (mkst R (zw (addr! (AddrAUS.f_inflate + 0x4e0))) M s6a_rom) R' HR Hfr Hms
       end.
  all: try side.
  all: try dside Hrod.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-IADISPB" G end.
  all: exists R'; split;
    [lazymatch goal with |- mstepsF _ _ _ (mkst _ (zw ?p) _ _) => let p' := eval vm_compute in p in change p with p' end;
     symex_pc_lit; exact Hms|].
  all: split; [symex_reg HR (26%bv : reg) as A; rewrite A; reflexivity|].
  all: split; [symex_reg HR (10%bv : reg) as A; rewrite A; f_equal; rewrite Z.shiftr_div_pow2 by lia; reflexivity|].
  all: split; [symex_reg HR (29%bv : reg) as A; rewrite A; f_equal; rewrite Z.shiftr_div_pow2 by lia; reflexivity|].
  all: first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

Lemma ia_disp_b_p2 : forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (k : Z) (R : bvmap 5 word) (M : word -> option byte) (FA S : Z),
8 <= k <= 15 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6BA.IbCtx6a.roda_clear M -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 9 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw FA -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 11 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw k ->
  0 < FA < 2 ^ 61 -> 0 < S < 2 ^ 61 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 528) 8 (S + 56) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 520) 8 (S + 108) ->
  (forall x : word, FA + 512 <= bv_unsigned x < FA + 520 -> M x <> None) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG FA 544 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
  exists R', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw pca_disp_k) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
                   (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.pca_arm (k + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.HEAD)))
                         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes M (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (FA + 512)) (Z_to_le_bytes 8 ((S + 108) / 2 ^ 3)))
                         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 26 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (-3) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (Z.shiftr (S + 108) 3) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 29 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (Z.shiftr (S + 56) 3)
    /\ (forall q, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in q [10; 11; 12; 26; 29]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' q = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R q).
Proof.
  intros RNG k R M FA S Hk Hrod H9 H11 HFA HS C528 C520 WF Rf Rimg.
  unfold pca_disp_k.
  assert (Hk' : k = 8 \/ k = 9 \/ k = 10 \/ k = 11 \/ k = 12 \/ k = 13 \/ k = 14 \/ k = 15) by lia.
  clear Hk.
  repeat (destruct Hk' as [-> | Hk']); [.. | subst k].
  8: lazymatch type of H11 with
       | getr _ _ = zw ?k =>
           let e := eval vm_compute in (iajt_off k) in
           symexF s6a_segs iaD_C 30%nat [true] [RVal (ELit e); RVal (EVar 33%nat); RVal (EVar 34%nat)]
             [(9, EVar 32%nat); (11, ELit k)]
             [(32%nat, 2 ^ 62); (33%nat, 2 ^ 62); (34%nat, 2 ^ 62)]
             NoRegions [FA; S + 56; S + 108] NoVals F0 F0' RNG
             (mkst R (zw (addr! (AddrAUS.f_inflate + 0x4e0))) M s6a_rom) R' HR Hfr Hms
       end.
  7: lazymatch type of H11 with
       | getr _ _ = zw ?k =>
           let e := eval vm_compute in (iajt_off k) in
           symexF s6a_segs iaD_C 30%nat [true] [RVal (ELit e); RVal (EVar 33%nat); RVal (EVar 34%nat)]
             [(9, EVar 32%nat); (11, ELit k)]
             [(32%nat, 2 ^ 62); (33%nat, 2 ^ 62); (34%nat, 2 ^ 62)]
             NoRegions [FA; S + 56; S + 108] NoVals F0 F0' RNG
             (mkst R (zw (addr! (AddrAUS.f_inflate + 0x4e0))) M s6a_rom) R' HR Hfr Hms
       end.
  6: lazymatch type of H11 with
       | getr _ _ = zw ?k =>
           let e := eval vm_compute in (iajt_off k) in
           symexF s6a_segs iaD_C 30%nat [true] [RVal (ELit e); RVal (EVar 33%nat); RVal (EVar 34%nat)]
             [(9, EVar 32%nat); (11, ELit k)]
             [(32%nat, 2 ^ 62); (33%nat, 2 ^ 62); (34%nat, 2 ^ 62)]
             NoRegions [FA; S + 56; S + 108] NoVals F0 F0' RNG
             (mkst R (zw (addr! (AddrAUS.f_inflate + 0x4e0))) M s6a_rom) R' HR Hfr Hms
       end.
  5: lazymatch type of H11 with
       | getr _ _ = zw ?k =>
           let e := eval vm_compute in (iajt_off k) in
           symexF s6a_segs iaD_C 30%nat [true] [RVal (ELit e); RVal (EVar 33%nat); RVal (EVar 34%nat)]
             [(9, EVar 32%nat); (11, ELit k)]
             [(32%nat, 2 ^ 62); (33%nat, 2 ^ 62); (34%nat, 2 ^ 62)]
             NoRegions [FA; S + 56; S + 108] NoVals F0 F0' RNG
             (mkst R (zw (addr! (AddrAUS.f_inflate + 0x4e0))) M s6a_rom) R' HR Hfr Hms
       end.
  4: lazymatch type of H11 with
       | getr _ _ = zw ?k =>
           let e := eval vm_compute in (iajt_off k) in
           symexF s6a_segs iaD_C 30%nat [true] [RVal (ELit e); RVal (EVar 33%nat); RVal (EVar 34%nat)]
             [(9, EVar 32%nat); (11, ELit k)]
             [(32%nat, 2 ^ 62); (33%nat, 2 ^ 62); (34%nat, 2 ^ 62)]
             NoRegions [FA; S + 56; S + 108] NoVals F0 F0' RNG
             (mkst R (zw (addr! (AddrAUS.f_inflate + 0x4e0))) M s6a_rom) R' HR Hfr Hms
       end.
  3: lazymatch type of H11 with
       | getr _ _ = zw ?k =>
           let e := eval vm_compute in (iajt_off k) in
           symexF s6a_segs iaD_C 30%nat [true] [RVal (ELit e); RVal (EVar 33%nat); RVal (EVar 34%nat)]
             [(9, EVar 32%nat); (11, ELit k)]
             [(32%nat, 2 ^ 62); (33%nat, 2 ^ 62); (34%nat, 2 ^ 62)]
             NoRegions [FA; S + 56; S + 108] NoVals F0 F0' RNG
             (mkst R (zw (addr! (AddrAUS.f_inflate + 0x4e0))) M s6a_rom) R' HR Hfr Hms
       end.
  2: lazymatch type of H11 with
       | getr _ _ = zw ?k =>
           let e := eval vm_compute in (iajt_off k) in
           symexF s6a_segs iaD_C 30%nat [true] [RVal (ELit e); RVal (EVar 33%nat); RVal (EVar 34%nat)]
             [(9, EVar 32%nat); (11, ELit k)]
             [(32%nat, 2 ^ 62); (33%nat, 2 ^ 62); (34%nat, 2 ^ 62)]
             NoRegions [FA; S + 56; S + 108] NoVals F0 F0' RNG
             (mkst R (zw (addr! (AddrAUS.f_inflate + 0x4e0))) M s6a_rom) R' HR Hfr Hms
       end.
  1: lazymatch type of H11 with
       | getr _ _ = zw ?k =>
           let e := eval vm_compute in (iajt_off k) in
           symexF s6a_segs iaD_C 30%nat [true] [RVal (ELit e); RVal (EVar 33%nat); RVal (EVar 34%nat)]
             [(9, EVar 32%nat); (11, ELit k)]
             [(32%nat, 2 ^ 62); (33%nat, 2 ^ 62); (34%nat, 2 ^ 62)]
             NoRegions [FA; S + 56; S + 108] NoVals F0 F0' RNG
             (mkst R (zw (addr! (AddrAUS.f_inflate + 0x4e0))) M s6a_rom) R' HR Hfr Hms
       end.
  all: try side.
  all: try dside Hrod.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-IADISPB" G end.
  all: exists R'; split;
    [lazymatch goal with |- mstepsF _ _ _ (mkst _ (zw ?p) _ _) => let p' := eval vm_compute in p in change p with p' end;
     symex_pc_lit; exact Hms|].
  all: split; [symex_reg HR (26%bv : reg) as A; rewrite A; reflexivity|].
  all: split; [symex_reg HR (10%bv : reg) as A; rewrite A; f_equal; rewrite Z.shiftr_div_pow2 by lia; reflexivity|].
  all: split; [symex_reg HR (29%bv : reg) as A; rewrite A; f_equal; rewrite Z.shiftr_div_pow2 by lia; reflexivity|].
  all: first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

Lemma ia_disp_b_p3 : forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (k : Z) (R : bvmap 5 word) (M : word -> option byte) (FA S : Z),
16 <= k <= 23 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6BA.IbCtx6a.roda_clear M -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 9 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw FA -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 11 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw k ->
  0 < FA < 2 ^ 61 -> 0 < S < 2 ^ 61 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 528) 8 (S + 56) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 520) 8 (S + 108) ->
  (forall x : word, FA + 512 <= bv_unsigned x < FA + 520 -> M x <> None) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG FA 544 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
  exists R', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw pca_disp_k) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
                   (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.pca_arm (k + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.HEAD)))
                         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes M (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (FA + 512)) (Z_to_le_bytes 8 ((S + 108) / 2 ^ 3)))
                         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 26 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (-3) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (Z.shiftr (S + 108) 3) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 29 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (Z.shiftr (S + 56) 3)
    /\ (forall q, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in q [10; 11; 12; 26; 29]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' q = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R q).
Proof.
  intros RNG k R M FA S Hk Hrod H9 H11 HFA HS C528 C520 WF Rf Rimg.
  unfold pca_disp_k.
  assert (Hk' : k = 16 \/ k = 17 \/ k = 18 \/ k = 19 \/ k = 20 \/ k = 21 \/ k = 22 \/ k = 23) by lia.
  clear Hk.
  repeat (destruct Hk' as [-> | Hk']); [.. | subst k].
  8: lazymatch type of H11 with
       | getr _ _ = zw ?k =>
           let e := eval vm_compute in (iajt_off k) in
           symexF s6a_segs iaD_C 30%nat [true] [RVal (ELit e); RVal (EVar 33%nat); RVal (EVar 34%nat)]
             [(9, EVar 32%nat); (11, ELit k)]
             [(32%nat, 2 ^ 62); (33%nat, 2 ^ 62); (34%nat, 2 ^ 62)]
             NoRegions [FA; S + 56; S + 108] NoVals F0 F0' RNG
             (mkst R (zw (addr! (AddrAUS.f_inflate + 0x4e0))) M s6a_rom) R' HR Hfr Hms
       end.
  7: lazymatch type of H11 with
       | getr _ _ = zw ?k =>
           let e := eval vm_compute in (iajt_off k) in
           symexF s6a_segs iaD_C 30%nat [true] [RVal (ELit e); RVal (EVar 33%nat); RVal (EVar 34%nat)]
             [(9, EVar 32%nat); (11, ELit k)]
             [(32%nat, 2 ^ 62); (33%nat, 2 ^ 62); (34%nat, 2 ^ 62)]
             NoRegions [FA; S + 56; S + 108] NoVals F0 F0' RNG
             (mkst R (zw (addr! (AddrAUS.f_inflate + 0x4e0))) M s6a_rom) R' HR Hfr Hms
       end.
  6: lazymatch type of H11 with
       | getr _ _ = zw ?k =>
           let e := eval vm_compute in (iajt_off k) in
           symexF s6a_segs iaD_C 30%nat [true] [RVal (ELit e); RVal (EVar 33%nat); RVal (EVar 34%nat)]
             [(9, EVar 32%nat); (11, ELit k)]
             [(32%nat, 2 ^ 62); (33%nat, 2 ^ 62); (34%nat, 2 ^ 62)]
             NoRegions [FA; S + 56; S + 108] NoVals F0 F0' RNG
             (mkst R (zw (addr! (AddrAUS.f_inflate + 0x4e0))) M s6a_rom) R' HR Hfr Hms
       end.
  5: lazymatch type of H11 with
       | getr _ _ = zw ?k =>
           let e := eval vm_compute in (iajt_off k) in
           symexF s6a_segs iaD_C 30%nat [true] [RVal (ELit e); RVal (EVar 33%nat); RVal (EVar 34%nat)]
             [(9, EVar 32%nat); (11, ELit k)]
             [(32%nat, 2 ^ 62); (33%nat, 2 ^ 62); (34%nat, 2 ^ 62)]
             NoRegions [FA; S + 56; S + 108] NoVals F0 F0' RNG
             (mkst R (zw (addr! (AddrAUS.f_inflate + 0x4e0))) M s6a_rom) R' HR Hfr Hms
       end.
  4: lazymatch type of H11 with
       | getr _ _ = zw ?k =>
           let e := eval vm_compute in (iajt_off k) in
           symexF s6a_segs iaD_C 30%nat [true] [RVal (ELit e); RVal (EVar 33%nat); RVal (EVar 34%nat)]
             [(9, EVar 32%nat); (11, ELit k)]
             [(32%nat, 2 ^ 62); (33%nat, 2 ^ 62); (34%nat, 2 ^ 62)]
             NoRegions [FA; S + 56; S + 108] NoVals F0 F0' RNG
             (mkst R (zw (addr! (AddrAUS.f_inflate + 0x4e0))) M s6a_rom) R' HR Hfr Hms
       end.
  3: lazymatch type of H11 with
       | getr _ _ = zw ?k =>
           let e := eval vm_compute in (iajt_off k) in
           symexF s6a_segs iaD_C 30%nat [true] [RVal (ELit e); RVal (EVar 33%nat); RVal (EVar 34%nat)]
             [(9, EVar 32%nat); (11, ELit k)]
             [(32%nat, 2 ^ 62); (33%nat, 2 ^ 62); (34%nat, 2 ^ 62)]
             NoRegions [FA; S + 56; S + 108] NoVals F0 F0' RNG
             (mkst R (zw (addr! (AddrAUS.f_inflate + 0x4e0))) M s6a_rom) R' HR Hfr Hms
       end.
  2: lazymatch type of H11 with
       | getr _ _ = zw ?k =>
           let e := eval vm_compute in (iajt_off k) in
           symexF s6a_segs iaD_C 30%nat [true] [RVal (ELit e); RVal (EVar 33%nat); RVal (EVar 34%nat)]
             [(9, EVar 32%nat); (11, ELit k)]
             [(32%nat, 2 ^ 62); (33%nat, 2 ^ 62); (34%nat, 2 ^ 62)]
             NoRegions [FA; S + 56; S + 108] NoVals F0 F0' RNG
             (mkst R (zw (addr! (AddrAUS.f_inflate + 0x4e0))) M s6a_rom) R' HR Hfr Hms
       end.
  1: lazymatch type of H11 with
       | getr _ _ = zw ?k =>
           let e := eval vm_compute in (iajt_off k) in
           symexF s6a_segs iaD_C 30%nat [true] [RVal (ELit e); RVal (EVar 33%nat); RVal (EVar 34%nat)]
             [(9, EVar 32%nat); (11, ELit k)]
             [(32%nat, 2 ^ 62); (33%nat, 2 ^ 62); (34%nat, 2 ^ 62)]
             NoRegions [FA; S + 56; S + 108] NoVals F0 F0' RNG
             (mkst R (zw (addr! (AddrAUS.f_inflate + 0x4e0))) M s6a_rom) R' HR Hfr Hms
       end.
  all: try side.
  all: try dside Hrod.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-IADISPB" G end.
  all: exists R'; split;
    [lazymatch goal with |- mstepsF _ _ _ (mkst _ (zw ?p) _ _) => let p' := eval vm_compute in p in change p with p' end;
     symex_pc_lit; exact Hms|].
  all: split; [symex_reg HR (26%bv : reg) as A; rewrite A; reflexivity|].
  all: split; [symex_reg HR (10%bv : reg) as A; rewrite A; f_equal; rewrite Z.shiftr_div_pow2 by lia; reflexivity|].
  all: split; [symex_reg HR (29%bv : reg) as A; rewrite A; f_equal; rewrite Z.shiftr_div_pow2 by lia; reflexivity|].
  all: first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

Lemma ia_disp_b_p4 : forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (k : Z) (R : bvmap 5 word) (M : word -> option byte) (FA S : Z),
24 <= k <= 30 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6BA.IbCtx6a.roda_clear M -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 9 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw FA -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 11 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw k ->
  0 < FA < 2 ^ 61 -> 0 < S < 2 ^ 61 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 528) 8 (S + 56) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 520) 8 (S + 108) ->
  (forall x : word, FA + 512 <= bv_unsigned x < FA + 520 -> M x <> None) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG FA 544 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
  exists R', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw pca_disp_k) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
                   (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.pca_arm (k + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.HEAD)))
                         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes M (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (FA + 512)) (Z_to_le_bytes 8 ((S + 108) / 2 ^ 3)))
                         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 26 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (-3) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (Z.shiftr (S + 108) 3) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 29 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (Z.shiftr (S + 56) 3)
    /\ (forall q, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in q [10; 11; 12; 26; 29]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' q = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R q).
Proof.
  intros RNG k R M FA S Hk Hrod H9 H11 HFA HS C528 C520 WF Rf Rimg.
  unfold pca_disp_k.
  assert (Hk' : k = 24 \/ k = 25 \/ k = 26 \/ k = 27 \/ k = 28 \/ k = 29 \/ k = 30) by lia.
  clear Hk.
  repeat (destruct Hk' as [-> | Hk']); [.. | subst k].
  7: lazymatch type of H11 with
       | getr _ _ = zw ?k =>
           let e := eval vm_compute in (iajt_off k) in
           symexF s6a_segs iaD_C 30%nat [true] [RVal (ELit e); RVal (EVar 33%nat); RVal (EVar 34%nat)]
             [(9, EVar 32%nat); (11, ELit k)]
             [(32%nat, 2 ^ 62); (33%nat, 2 ^ 62); (34%nat, 2 ^ 62)]
             NoRegions [FA; S + 56; S + 108] NoVals F0 F0' RNG
             (mkst R (zw (addr! (AddrAUS.f_inflate + 0x4e0))) M s6a_rom) R' HR Hfr Hms
       end.
  6: lazymatch type of H11 with
       | getr _ _ = zw ?k =>
           let e := eval vm_compute in (iajt_off k) in
           symexF s6a_segs iaD_C 30%nat [true] [RVal (ELit e); RVal (EVar 33%nat); RVal (EVar 34%nat)]
             [(9, EVar 32%nat); (11, ELit k)]
             [(32%nat, 2 ^ 62); (33%nat, 2 ^ 62); (34%nat, 2 ^ 62)]
             NoRegions [FA; S + 56; S + 108] NoVals F0 F0' RNG
             (mkst R (zw (addr! (AddrAUS.f_inflate + 0x4e0))) M s6a_rom) R' HR Hfr Hms
       end.
  5: lazymatch type of H11 with
       | getr _ _ = zw ?k =>
           let e := eval vm_compute in (iajt_off k) in
           symexF s6a_segs iaD_C 30%nat [true] [RVal (ELit e); RVal (EVar 33%nat); RVal (EVar 34%nat)]
             [(9, EVar 32%nat); (11, ELit k)]
             [(32%nat, 2 ^ 62); (33%nat, 2 ^ 62); (34%nat, 2 ^ 62)]
             NoRegions [FA; S + 56; S + 108] NoVals F0 F0' RNG
             (mkst R (zw (addr! (AddrAUS.f_inflate + 0x4e0))) M s6a_rom) R' HR Hfr Hms
       end.
  4: lazymatch type of H11 with
       | getr _ _ = zw ?k =>
           let e := eval vm_compute in (iajt_off k) in
           symexF s6a_segs iaD_C 30%nat [true] [RVal (ELit e); RVal (EVar 33%nat); RVal (EVar 34%nat)]
             [(9, EVar 32%nat); (11, ELit k)]
             [(32%nat, 2 ^ 62); (33%nat, 2 ^ 62); (34%nat, 2 ^ 62)]
             NoRegions [FA; S + 56; S + 108] NoVals F0 F0' RNG
             (mkst R (zw (addr! (AddrAUS.f_inflate + 0x4e0))) M s6a_rom) R' HR Hfr Hms
       end.
  3: lazymatch type of H11 with
       | getr _ _ = zw ?k =>
           let e := eval vm_compute in (iajt_off k) in
           symexF s6a_segs iaD_C 30%nat [true] [RVal (ELit e); RVal (EVar 33%nat); RVal (EVar 34%nat)]
             [(9, EVar 32%nat); (11, ELit k)]
             [(32%nat, 2 ^ 62); (33%nat, 2 ^ 62); (34%nat, 2 ^ 62)]
             NoRegions [FA; S + 56; S + 108] NoVals F0 F0' RNG
             (mkst R (zw (addr! (AddrAUS.f_inflate + 0x4e0))) M s6a_rom) R' HR Hfr Hms
       end.
  2: lazymatch type of H11 with
       | getr _ _ = zw ?k =>
           let e := eval vm_compute in (iajt_off k) in
           symexF s6a_segs iaD_C 30%nat [true] [RVal (ELit e); RVal (EVar 33%nat); RVal (EVar 34%nat)]
             [(9, EVar 32%nat); (11, ELit k)]
             [(32%nat, 2 ^ 62); (33%nat, 2 ^ 62); (34%nat, 2 ^ 62)]
             NoRegions [FA; S + 56; S + 108] NoVals F0 F0' RNG
             (mkst R (zw (addr! (AddrAUS.f_inflate + 0x4e0))) M s6a_rom) R' HR Hfr Hms
       end.
  1: lazymatch type of H11 with
       | getr _ _ = zw ?k =>
           let e := eval vm_compute in (iajt_off k) in
           symexF s6a_segs iaD_C 30%nat [true] [RVal (ELit e); RVal (EVar 33%nat); RVal (EVar 34%nat)]
             [(9, EVar 32%nat); (11, ELit k)]
             [(32%nat, 2 ^ 62); (33%nat, 2 ^ 62); (34%nat, 2 ^ 62)]
             NoRegions [FA; S + 56; S + 108] NoVals F0 F0' RNG
             (mkst R (zw (addr! (AddrAUS.f_inflate + 0x4e0))) M s6a_rom) R' HR Hfr Hms
       end.
  all: try side.
  all: try dside Hrod.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-IADISPB" G end.
  all: exists R'; split;
    [lazymatch goal with |- mstepsF _ _ _ (mkst _ (zw ?p) _ _) => let p' := eval vm_compute in p in change p with p' end;
     symex_pc_lit; exact Hms|].
  all: split; [symex_reg HR (26%bv : reg) as A; rewrite A; reflexivity|].
  all: split; [symex_reg HR (10%bv : reg) as A; rewrite A; f_equal; rewrite Z.shiftr_div_pow2 by lia; reflexivity|].
  all: split; [symex_reg HR (29%bv : reg) as A; rewrite A; f_equal; rewrite Z.shiftr_div_pow2 by lia; reflexivity|].
  all: first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

Lemma ia_disp_b : forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (k : Z) (R : bvmap 5 word) (M : word -> option byte) (FA S : Z),
  0 <= k <= 30 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6BA.IbCtx6a.roda_clear M -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 9 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw FA -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 11 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw k ->
  0 < FA < 2 ^ 61 -> 0 < S < 2 ^ 61 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 528) 8 (S + 56) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 520) 8 (S + 108) ->
  (forall x : word, FA + 512 <= bv_unsigned x < FA + 520 -> M x <> None) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG FA 544 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
  exists R', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw pca_disp_k) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
                   (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.pca_arm (k + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.HEAD)))
                         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes M (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (FA + 512)) (Z_to_le_bytes 8 ((S + 108) / 2 ^ 3)))
                         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 26 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (-3) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (Z.shiftr (S + 108) 3) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 29 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (Z.shiftr (S + 56) 3)
    /\ (forall q, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in q [10; 11; 12; 26; 29]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' q = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R q).
Proof.
  intros RNG k R M FA S Hk.
  destruct (Z_lt_le_dec k 8) as [Q1|Q1]; [exact (ia_disp_b_p1 RNG k R M FA S ltac:(lia))|].
  destruct (Z_lt_le_dec k 16) as [Q2|Q2]; [exact (ia_disp_b_p2 RNG k R M FA S ltac:(lia))|].
  destruct (Z_lt_le_dec k 24) as [Q3|Q3]; [exact (ia_disp_b_p3 RNG k R M FA S ltac:(lia))|].
  exact (ia_disp_b_p4 RNG k R M FA S ltac:(lia)).
Qed.





Lemma ia_disp : forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (m : Z) (R : bvmap 5 word) (M : word -> option byte) (FA S : Z),
  ia_tmode m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6BA.IbCtx6a.roda_clear M ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 9 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw FA -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 15 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (S + 8) ->
  0 < FA < 2 ^ 61 -> FA mod 32 = 0 -> 0 < S < 2 ^ 59 -> S mod 16 = 0 ->
  (S + 12 <= FA + 440 \/ FA + 512 <= S + 8) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 504) 8 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (S + 8)) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M S 7176 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (S + 8) 4 m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 440) 8 (- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.HEAD) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 528) 8 (S + 56) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 520) 8 (S + 108) ->
  (forall x : word, FA + 512 <= bv_unsigned x < FA + 520 -> M x <> None) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG FA 544 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG S 7176 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (S / 2 ^ 3 + 2147450880) 897 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
  exists R', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.pca_disp) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
                   (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.pca_arm m))
                         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes M (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (FA + 512)) (Z_to_le_bytes 8 ((S + 108) / 2 ^ 3))) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 26 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (-3) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (Z.shiftr (S + 108) 3) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 29 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (Z.shiftr (S + 56) 3)
    /\ (forall q, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in q [10; 11; 12; 26; 29]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' q = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R q).
Proof.
  intros RNG m R M FA S Hm Hrod H9 H15 HFA HFAa HS HSa D1 C504 ZS Cm C464 C528 C520 WF Rf Rs Rsh Rimg.
  destruct (ia_disp_a RNG m R M FA S Hm H9 H15 HFA HFAa HS HSa D1 C504 ZS Cm C464 Rf Rs Rsh) as (R1 & MS1 & R1_11 & FR1).
  assert (Hk : 0 <= m - HEAD <= 30) by (unfold ia_tmode, HEAD, MEM in *; lia).
  destruct (ia_disp_b RNG (m - HEAD) R1 M FA S Hk Hrod ltac:(rewrite (FR1 (9%bv : reg) eq_refl); exact H9) R1_11
              HFA ltac:(lia) C528 C520 WF Rf Rimg)
    as (R2 & MS2 & R2_26 & R2_10 & R2_29 & FR2).
  replace (m - HEAD + HEAD) with m in MS2 by lia.
  exists R2. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2)|].
  do 3 (split; [assumption|]).
  intros q Hq. rewrite (FR2 q ltac:(eapply reg_in_sub; [| exact Hq]; reflexivity)).
  exact (FR1 q ltac:(eapply reg_in_sub; [| exact Hq]; reflexivity)).
Qed.
End FXG.
