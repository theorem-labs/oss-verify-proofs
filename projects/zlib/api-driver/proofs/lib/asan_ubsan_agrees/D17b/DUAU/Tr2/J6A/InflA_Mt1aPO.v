From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A Require Import SymSplitF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InflateGarbBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6BP Require Import IbA_LenSp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_LenFast2a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Local Ltac lia_hd :=
  first [ lia
        | match goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_LenFast2a.lhd ?P |- _ => let A := fresh in assert (A : P) by exact H; lia end
        | match goal with H1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_LenFast2a.lhd ?P1, H2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_LenFast2a.lhd ?P2 |- _ =>
            let A := fresh in let B := fresh in assert (A : P1) by exact H1; assert (B : P2) by exact H2; lia end ].
Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_32_small by lia; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_small by lia; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia_hd ]
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in_sub; [| exact Hq]; reflexivity].
Local Ltac regv HR r :=
  let Q := fresh "Q" in
  symex_reg HR r as Q; rewrite Q; first [reflexivity | f_equal; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap32_small, ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_small by lia; lia].
                                         
Local Ltac regm HR r :=
  let Q := fresh "Q" in
  symex_reg HR r as Q; rewrite Q; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap32_small, ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_small by lia; rewrite ?(Z.mod_small _ (2 ^ 32)) by lia;
  first [reflexivity | f_equal; lia].
Local Ltac hms Hms :=
  symex_pc_lit; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_small in Hms by lia;
  lazymatch type of Hms with ?T => lazymatch goal with |- T => exact Hms | |- _ => idtac "HMS" T; fail end end.
Local Ltac sh_sep1 :=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + 2147450880 + 1 <= _ \/ _ =>
      replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia; sh_sep
  end.
                                                                                      
Local Ltac ub_null :=
  lazymatch goal with
  | |- Z.lxor (if 0 <? ?a then 1 else 0) (if ?t <? 1 then 1 else 0) <> 0 =>
      destruct (Z.ltb_spec 0 a); [| exfalso; lia];
      destruct (Z.ltb_spec t 1); [exfalso | cbn; discriminate];
      rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_32_small in * by lia; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_small in * by lia;
      rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap32_small in * by lia; rewrite ?Z.mod_small in * by lia;
      first [ lia
            | lazymatch goal with
              | Hlt : Z.lxor ?x ?y < 1 |- _ =>
                  assert (Z.lxor x y <> 0) by (let E := fresh in intro E; apply Z.lxor_eq in E; lia);
                  assert (0 <= Z.lxor x y) by (apply Z.lxor_nonneg; lia); lia
              end ]
  end.

Definition mtH_MJOIN : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x4464)).
Definition mtH_MSG_FB : Z := AddrAU.d_inflate____str__16.                                                 
Definition mtH_wsel (cw wnext wsize : Z) : Z * Z :=
  if wnext <? cw then (cw - wnext, wsize - (cw - wnext)) else (cw, wnext - cw).
Definition mtH_clamp (len c : Z) : Z := if len <? c then len else c.
Definition mtH_cp (left c0 : Z) : Z := if c0 <? left then c0 else left.
Definition mtH_P_C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [] [mtH_MJOIN; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_disp] [].

Section Pre.
  Variables (Mb : word -> option byte) (Rb : bvmap 5 word)
    (FA S ZP off out pp left len whave wnext wsize WB have bits : Z).
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis H9 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA.
  Hypothesis H15 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 8).
  Hypothesis H5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bits.
  Hypothesis H17 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw have.
  Hypothesis H25 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2147450880.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HZ : 0 < ZP < 2 ^ 47.
  Hypothesis Hoff : 1 <= off <= 32768.
  Hypothesis Hout : 0 <= out - left < 2 ^ 31 /\ out < 2 ^ 32.
  Hypothesis Hl : 1 <= left < 2 ^ 31.
  Hypothesis Hpp : off < pp < 2 ^ 63.
  Hypothesis Hlen : 0 <= len < 2 ^ 31.
  Hypothesis Hwin : 0 <= whave <= wsize /\ 0 <= wnext <= wsize /\ wsize < 2 ^ 31.
  Hypothesis HWB : 0 <= WB < 2 ^ 47.
  Hypothesis Hbits : 0 <= bits < 64.
  Hypothesis Hhave : 0 <= have < 2 ^ 31.
  Hypothesis DSF : S + 7176 <= FA \/ FA + 544 <= S.
  Hypothesis DZF : ZP + 112 <= FA \/ FA + 544 <= ZP.
  Hypothesis DZS : ZP + 112 <= S \/ S + 7176 <= ZP.
  Hypothesis AmF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng FA 544.
  Hypothesis AmS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S 7176.
  Hypothesis AmZ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng ZP 112.
  Hypothesis ZS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb S 7176.
  Hypothesis ZZ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb ZP 112.
  Hypothesis C496 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 496) 8 left.
  Hypothesis C184 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 184) 8 (S + 112).
  Hypothesis C136 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 136) 8 (S + 76).
  Hypothesis C424 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 424) 8 out.
  Hypothesis C464 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 464) 8 pp.
  Hypothesis C80 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 80) 8 (S + 7160).
  Hypothesis C56 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 56) 8 (S + 80).
  Hypothesis C64 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 64) 8 (S + 88).
  Hypothesis C248 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 248) 8 (S + 72).
  Hypothesis C224 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 224) 8 (ZP + 48).
  Hypothesis C512 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 512) 8 (Z.shiftr (S + 108) 3).
  Hypothesis C520 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 520) 8 (S + 108).
  Hypothesis C504 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 504) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 8)).
  Hypothesis C488 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 488) 8 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.BAD.
  Hypothesis COF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (S + 112) 4 off.
  Hypothesis CWH : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (S + 76) 4 whave.
  Hypothesis CWN : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (S + 80) 4 wnext.
  Hypothesis CWS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (S + 72) 4 wsize.
  Hypothesis CSN : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (S + 7160) 4 1.
  Hypothesis CWB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (S + 88) 8 WB.
  Hypothesis CL : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (S + 108) 4 len.
  Hypothesis W48 : forall x : word, ZP + 48 <= bv_unsigned x < ZP + 56 -> Mb x <> None.
  Hypothesis W8 : forall x : word, S + 8 <= bv_unsigned x < S + 12 -> Mb x <> None.
  Hypothesis Rf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG FA 544.
  Hypothesis Rs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S 7176.
  Hypothesis Rsh : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (S / 2 ^ 3 + 2147450880) 897.
  Hypothesis Rz : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG ZP 112.
  Hypothesis Rzsh : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (ZP / 2 ^ 3 + 2147450880) 14.

  Definition mtH_bad_mem : word -> option BvBase.byte :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (ZP + 48)) (Z_to_le_bytes 8 mtH_MSG_FB)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 8)) (Z_to_le_bytes 4 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.BAD).

  Local Ltac pre_run brs0 rds0 :=
    let brs := eval cbv [app] in brs0 in
    let rds := eval cbv [app] in rds0 in
    let R' := fresh "R'" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
    symexF s6a_segs mtH_P_C 90%nat brs rds
      [(9, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat); (15, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 33%nat); (5, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 34%nat); (17, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 35%nat); (21, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 64); (35%nat, 2^31); (36%nat, 2^31); (37%nat, 2^48);
       (38%nat, 2^48); (39%nat, 32769); (40%nat, 2^32); (41%nat, 2^63); (42%nat, 2^57); (43%nat, 2^48);
       (44%nat, 2^31); (45%nat, 2^31); (46%nat, 2^48); (47%nat, 2^48); (48%nat, 2^31); (49%nat, 2^48);
       (50%nat, 2^48); (51%nat, 2^47); (52%nat, 2^31); (53%nat, 2^48); (54%nat, 2^57); (55%nat, 2^15)]
      NoRegions [FA; S + 8; bits; have; left; S + 112; S + 76; off; out; pp; (S + 108) / 2 ^ 3; S + 108; len;
                 whave; S + 7160; S + 80; wnext; S + 88; S + 72; WB; wsize; ZP + 48; (S + 8) / 2 ^ 3; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.BAD]
      NoVals F0 F0' RNG
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x41f0))) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) R' HR Hfr Hms;
    try sh_rd; try sh_sep; try sh_sep1; try side; try (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.BAD; lia);
    try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end);
    try ub_null.
  Local Ltac pre_run_open brs0 rds0 :=
    let brs := eval cbv [app] in brs0 in
    let rds := eval cbv [app] in rds0 in
    let R' := fresh "R'" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
    symF_open s6a_segs mtH_P_C 90%nat brs rds
      [(9, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat); (15, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 33%nat); (5, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 34%nat); (17, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 35%nat); (21, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 64); (35%nat, 2^31); (36%nat, 2^31); (37%nat, 2^48);
       (38%nat, 2^48); (39%nat, 32769); (40%nat, 2^32); (41%nat, 2^63); (42%nat, 2^57); (43%nat, 2^48);
       (44%nat, 2^31); (45%nat, 2^31); (46%nat, 2^48); (47%nat, 2^48); (48%nat, 2^31); (49%nat, 2^48);
       (50%nat, 2^48); (51%nat, 2^47); (52%nat, 2^31); (53%nat, 2^48); (54%nat, 2^57); (55%nat, 2^15)]
      NoRegions [FA; S + 8; bits; have; left; S + 112; S + 76; off; out; pp; (S + 108) / 2 ^ 3; S + 108; len;
                 whave; S + 7160; S + 80; wnext; S + 88; S + 72; WB; wsize; ZP + 48; (S + 8) / 2 ^ 3; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.BAD]
      NoVals F0 F0' RNG
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x41f0))) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) R' HR Hfr Hms.
  Local Ltac pre_run_post :=
    try sh_rd; try sh_sep; try sh_sep1; try side; try (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.BAD; lia);
    try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end);
    try ub_null.

  Local Ltac pre_open :=
    assert (B92 : 0 <= (S + 108) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]);
    assert (B8 : 0 <= (S + 8) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]);
    assert (C512' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 512) 8 ((S + 108) / 2 ^ 3)) by (rewrite <- Z.shiftr_div_pow2 by lia; exact C512);
    assert (C504' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 504) 8 ((S + 8) / 2 ^ 3 + 2147450880))
      by (rewrite <- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowSym.shadow_of_div; exact C504);
    let hide H := (let T := type of H in change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_LenFast2a.lhd T) in H) in hide DSF; hide DZF; hide DZS.

  Local Ltac join_fin HR Hfr Hms :=
    split; [hms Hms|];
    split; [regv HR (13%bv : reg)|]; split; [first [regv HR (14%bv : reg) | regm HR (14%bv : reg)]|];
    split; [regv HR (15%bv : reg)|]; split; [regv HR (28%bv : reg)|]; split; [regv HR (7%bv : reg)|];
    fr_done Hfr.

                        

                     

                                                                                            
  Local Notation win_rd_head :=
    [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 36%nat); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 37%nat); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 38%nat); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 39%nat);
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 40%nat); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 45%nat); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 46%nat); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 47%nat); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0);
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 48%nat); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 49%nat); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 50%nat)] (only parsing).
  Local Notation win_rd_A := [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 51%nat); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 52%nat)] (only parsing).
  Local Notation win_rd_B := [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 51%nat)] (only parsing).
  Local Notation win_rd_tail :=
    [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 42%nat); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 43%nat); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 44%nat)] (only parsing).
  Local Notation win_br_A := [true; false; false; false; true; false; false; true; false; true; true; false]
    (only parsing).
  Local Notation win_br_B := [true; false; false; false; true; false; true; true; true; true; false] (only parsing).

                        




  Lemma iamtH_pre_out : off <= out - left ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_arm OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.MATCH)) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw mtH_MJOIN) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (mtH_cp left len) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (pp - off)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 108) / 2 ^ 3 + 2147450880) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bits /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 7 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw have
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [7; 10; 11; 12; 13; 14; 15; 28]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb q).
  Proof.
    intros GE. pre_open.
    replace (pca_arm MATCH) with (addr! (AddrAU.f_inflate + 0x41f0)) by (vm_compute; reflexivity).
    unfold mtH_MJOIN, mtH_cp. symex_pc_lit.
    destruct (Z.ltb_spec len left) as [LL|LL].
    - pre_run_open [true; false; true; true; true; false; false; true]
        [RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (ELit 0); RVal (EVar 38%nat); RVal (EVar 39%nat);
         RVal (EVar 40%nat); RVal (EVar 41%nat); RVal (EVar 42%nat); RVal (ELit 0); RVal (EVar 43%nat);
         RVal (EVar 44%nat)].
      6: symF_cut_acc.
      22: (symF_go; (pre_run_post)).
      21: (symF_go; (pre_run_post)).
      20: (symF_go; (pre_run_post)).
      19: (symF_go; (pre_run_post)).
      18: (symF_go; (pre_run_post)).
      17: (symF_go; (pre_run_post)).
      16: (symF_go; (pre_run_post)).
      15: (symF_go; (pre_run_post)).
      14: (symF_go; (pre_run_post)).
      13: (symF_go; (pre_run_post)).
      12: (symF_go; (pre_run_post)).
      11: (symF_go; (pre_run_post)).
      10: (symF_go; (pre_run_post)).
      9: (symF_go; (pre_run_post)).
      8: (symF_go; (pre_run_post)).
      7: (symF_go; (pre_run_post)).
      6: (symF_go; (pre_run_post)).
      5: symF_cut_sok.
      9: (symF_go; (pre_run_post)).
      8: (symF_go; (pre_run_post)).
      7: (symF_go; (pre_run_post)).
      6: (symF_go; (pre_run_post)).
      5: (symF_go; (pre_run_post)).
      4: symF_cut_fb.
      3: symF_cut_vb.
      50: (symF_go; (pre_run_post)).
      49: (symF_go; (pre_run_post)).
      48: (symF_go; (pre_run_post)).
      47: (symF_go; (pre_run_post)).
      46: (symF_go; (pre_run_post)).
      45: (symF_go; (pre_run_post)).
      44: (symF_go; (pre_run_post)).
      43: (symF_go; (pre_run_post)).
      42: (symF_go; (pre_run_post)).
      41: (symF_go; (pre_run_post)).
      40: (symF_go; (pre_run_post)).
      39: (symF_go; (pre_run_post)).
      38: (symF_go; (pre_run_post)).
      37: (symF_go; (pre_run_post)).
      36: (symF_go; (pre_run_post)).
      35: (symF_go; (pre_run_post)).
      34: (symF_go; (pre_run_post)).
      33: (symF_go; (pre_run_post)).
      32: (symF_go; (pre_run_post)).
      31: (symF_go; (pre_run_post)).
      30: (symF_go; (pre_run_post)).
      29: (symF_go; (pre_run_post)).
      28: (symF_go; (pre_run_post)).
      27: (symF_go; (pre_run_post)).
      26: (symF_go; (pre_run_post)).
      25: (symF_go; (pre_run_post)).
      24: (symF_go; (pre_run_post)).
      23: (symF_go; (pre_run_post)).
      22: (symF_go; (pre_run_post)).
      21: (symF_go; (pre_run_post)).
      20: (symF_go; (pre_run_post)).
      19: (symF_go; (pre_run_post)).
      18: (symF_go; (pre_run_post)).
      17: (symF_go; (pre_run_post)).
      16: (symF_go; (pre_run_post)).
      15: (symF_go; (pre_run_post)).
      14: (symF_go; (pre_run_post)).
      13: (symF_go; (pre_run_post)).
      12: (symF_go; (pre_run_post)).
      11: (symF_go; (pre_run_post)).
      10: (symF_go; (pre_run_post)).
      9: (symF_go; (pre_run_post)).
      8: (symF_go; (pre_run_post)).
      7: (symF_go; (pre_run_post)).
      6: (symF_go; (pre_run_post)).
      5: (symF_go; (pre_run_post)).
      4: (symF_go; (pre_run_post)).
      3: (symF_go; (pre_run_post)).
      2: symF_cut_pins.
      6: (symF_go; (pre_run_post)).
      5: (symF_go; (pre_run_post)).
      4: (symF_go; (pre_run_post)).
      3: (symF_go; (pre_run_post)).
      2: (symF_go; (pre_run_post)).
      1: symF_cut_sc.
      19: (symF_go; (pre_run_post)).
      18: (symF_go; (pre_run_post)).
      17: (symF_go; (pre_run_post)).
      16: (symF_go; (pre_run_post)).
      15: (symF_go; (pre_run_post)).
      14: (symF_go; (pre_run_post)).
      13: (symF_go; (pre_run_post)).
      12: (symF_go; (pre_run_post)).
      11: (symF_go; (pre_run_post)).
      10: (symF_go; (pre_run_post)).
      9: (symF_go; (pre_run_post)).
      8: (symF_go; (pre_run_post)).
      7: (symF_go; (pre_run_post)).
      6: (symF_go; (pre_run_post)).
      5: (symF_go; (pre_run_post)).
      4: (symF_go; (pre_run_post)).
      3: (symF_go; (pre_run_post)).
      2: (symF_go; (pre_run_post)).
      1: (symF_go; (pre_run_post)).
      all: pre_run_post.
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IAMPO0" G end.
      exists R'. join_fin HR Hfr Hms.
    - pre_run_open [true; false; true; true; true; false; true; false]
        [RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (ELit 0); RVal (EVar 38%nat); RVal (EVar 39%nat);
         RVal (EVar 40%nat); RVal (EVar 41%nat); RVal (EVar 42%nat); RVal (ELit 0); RVal (EVar 43%nat);
         RVal (EVar 44%nat)].
      6: symF_cut_acc.
      23: (symF_go; (pre_run_post)).
      22: (symF_go; (pre_run_post)).
      21: (symF_go; (pre_run_post)).
      20: (symF_go; (pre_run_post)).
      19: (symF_go; (pre_run_post)).
      18: (symF_go; (pre_run_post)).
      17: (symF_go; (pre_run_post)).
      16: (symF_go; (pre_run_post)).
      15: (symF_go; (pre_run_post)).
      14: (symF_go; (pre_run_post)).
      13: (symF_go; (pre_run_post)).
      12: (symF_go; (pre_run_post)).
      11: (symF_go; (pre_run_post)).
      10: (symF_go; (pre_run_post)).
      9: (symF_go; (pre_run_post)).
      8: (symF_go; (pre_run_post)).
      7: (symF_go; (pre_run_post)).
      6: (symF_go; (pre_run_post)).
      5: symF_cut_sok.
      9: (symF_go; (pre_run_post)).
      8: (symF_go; (pre_run_post)).
      7: (symF_go; (pre_run_post)).
      6: (symF_go; (pre_run_post)).
      5: (symF_go; (pre_run_post)).
      4: symF_cut_fb.
      3: symF_cut_vb.
      50: (symF_go; (pre_run_post)).
      49: (symF_go; (pre_run_post)).
      48: (symF_go; (pre_run_post)).
      47: (symF_go; (pre_run_post)).
      46: (symF_go; (pre_run_post)).
      45: (symF_go; (pre_run_post)).
      44: (symF_go; (pre_run_post)).
      43: (symF_go; (pre_run_post)).
      42: (symF_go; (pre_run_post)).
      41: (symF_go; (pre_run_post)).
      40: (symF_go; (pre_run_post)).
      39: (symF_go; (pre_run_post)).
      38: (symF_go; (pre_run_post)).
      37: (symF_go; (pre_run_post)).
      36: (symF_go; (pre_run_post)).
      35: (symF_go; (pre_run_post)).
      34: (symF_go; (pre_run_post)).
      33: (symF_go; (pre_run_post)).
      32: (symF_go; (pre_run_post)).
      31: (symF_go; (pre_run_post)).
      30: (symF_go; (pre_run_post)).
      29: (symF_go; (pre_run_post)).
      28: (symF_go; (pre_run_post)).
      27: (symF_go; (pre_run_post)).
      26: (symF_go; (pre_run_post)).
      25: (symF_go; (pre_run_post)).
      24: (symF_go; (pre_run_post)).
      23: (symF_go; (pre_run_post)).
      22: (symF_go; (pre_run_post)).
      21: (symF_go; (pre_run_post)).
      20: (symF_go; (pre_run_post)).
      19: (symF_go; (pre_run_post)).
      18: (symF_go; (pre_run_post)).
      17: (symF_go; (pre_run_post)).
      16: (symF_go; (pre_run_post)).
      15: (symF_go; (pre_run_post)).
      14: (symF_go; (pre_run_post)).
      13: (symF_go; (pre_run_post)).
      12: (symF_go; (pre_run_post)).
      11: (symF_go; (pre_run_post)).
      10: (symF_go; (pre_run_post)).
      9: (symF_go; (pre_run_post)).
      8: (symF_go; (pre_run_post)).
      7: (symF_go; (pre_run_post)).
      6: (symF_go; (pre_run_post)).
      5: (symF_go; (pre_run_post)).
      4: (symF_go; (pre_run_post)).
      3: (symF_go; (pre_run_post)).
      2: symF_cut_pins.
      6: (symF_go; (pre_run_post)).
      5: (symF_go; (pre_run_post)).
      4: (symF_go; (pre_run_post)).
      3: (symF_go; (pre_run_post)).
      2: (symF_go; (pre_run_post)).
      1: symF_cut_sc.
      19: (symF_go; (pre_run_post)).
      18: (symF_go; (pre_run_post)).
      17: (symF_go; (pre_run_post)).
      16: (symF_go; (pre_run_post)).
      15: (symF_go; (pre_run_post)).
      14: (symF_go; (pre_run_post)).
      13: (symF_go; (pre_run_post)).
      12: (symF_go; (pre_run_post)).
      11: (symF_go; (pre_run_post)).
      10: (symF_go; (pre_run_post)).
      9: (symF_go; (pre_run_post)).
      8: (symF_go; (pre_run_post)).
      7: (symF_go; (pre_run_post)).
      6: (symF_go; (pre_run_post)).
      5: (symF_go; (pre_run_post)).
      4: (symF_go; (pre_run_post)).
      3: (symF_go; (pre_run_post)).
      2: (symF_go; (pre_run_post)).
      1: (symF_go; (pre_run_post)).
      all: pre_run_post.
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IAMPO1" G end.
      exists R'. join_fin HR Hfr Hms.
  Qed.

  Lemma iamtH_pre_bad : out - left < off -> whave < off - (out - left) ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_arm OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.MATCH)) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_disp) mtH_bad_mem OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 11; 12; 13; 14]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb q).
  Proof.
    intros LT BW. pre_open.
    replace (pca_arm MATCH) with (addr! (AddrAU.f_inflate + 0x41f0)) by (vm_compute; reflexivity).
    unfold pca_disp, mtH_bad_mem, mtH_MSG_FB. symex_pc_lit.
    pre_run_open [true; false; false; false; false; false; false; true; true]
      [RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (ELit 0); RVal (EVar 38%nat); RVal (EVar 39%nat);
       RVal (EVar 40%nat); RVal (ELit 0); RVal (EVar 45%nat); RVal (EVar 46%nat); RVal (ELit 0); RVal (ELit 1);
       RVal (EVar 53%nat); RVal (ELit 0); RVal (EAdd (EVar 54%nat) (ELit 2147450880)); RVal (ELit 0);
       RVal (EVar 55%nat)].
    6: symF_cut_acc.
    24: (symF_go; (pre_run_post)).
    23: (symF_go; (pre_run_post)).
    22: (symF_go; (pre_run_post)).
    21: (symF_go; (pre_run_post)).
    20: (symF_go; (pre_run_post)).
    19: (symF_go; (pre_run_post)).
    18: (symF_go; (pre_run_post)).
    17: (symF_go; (pre_run_post)).
    16: (symF_go; (pre_run_post)).
    15: (symF_go; (pre_run_post)).
    14: (symF_go; (pre_run_post)).
    13: (symF_go; (pre_run_post)).
    12: (symF_go; (pre_run_post)).
    11: (symF_go; (pre_run_post)).
    10: (symF_go; (pre_run_post)).
    9: (symF_go; (pre_run_post)).
    8: (symF_go; (pre_run_post)).
    7: (symF_go; (pre_run_post)).
    6: (symF_go; (pre_run_post)).
    5: symF_cut_sok.
    17: (symF_go; (pre_run_post)).
    16: (symF_go; (pre_run_post)).
    15: (symF_go; (pre_run_post)).
    14: (symF_go; (pre_run_post)).
    13: (symF_go; (pre_run_post)).
    12: (symF_go; (pre_run_post)).
    11: (symF_go; (pre_run_post)).
    10: (symF_go; (pre_run_post)).
    9: (symF_go; (pre_run_post)).
    8: (symF_go; (pre_run_post)).
    7: (symF_go; (pre_run_post)).
    6: (symF_go; (pre_run_post)).
    5: (symF_go; (pre_run_post)).
    4: symF_cut_fb.
    3: symF_cut_vb.
    50: (symF_go; (pre_run_post)).
    49: (symF_go; (pre_run_post)).
    48: (symF_go; (pre_run_post)).
    47: (symF_go; (pre_run_post)).
    46: (symF_go; (pre_run_post)).
    45: (symF_go; (pre_run_post)).
    44: (symF_go; (pre_run_post)).
    43: (symF_go; (pre_run_post)).
    42: (symF_go; (pre_run_post)).
    41: (symF_go; (pre_run_post)).
    40: (symF_go; (pre_run_post)).
    39: (symF_go; (pre_run_post)).
    38: (symF_go; (pre_run_post)).
    37: (symF_go; (pre_run_post)).
    36: (symF_go; (pre_run_post)).
    35: (symF_go; (pre_run_post)).
    34: (symF_go; (pre_run_post)).
    33: (symF_go; (pre_run_post)).
    32: (symF_go; (pre_run_post)).
    31: (symF_go; (pre_run_post)).
    30: (symF_go; (pre_run_post)).
    29: (symF_go; (pre_run_post)).
    28: (symF_go; (pre_run_post)).
    27: (symF_go; (pre_run_post)).
    26: (symF_go; (pre_run_post)).
    25: (symF_go; (pre_run_post)).
    24: (symF_go; (pre_run_post)).
    23: (symF_go; (pre_run_post)).
    22: (symF_go; (pre_run_post)).
    21: (symF_go; (pre_run_post)).
    20: (symF_go; (pre_run_post)).
    19: (symF_go; (pre_run_post)).
    18: (symF_go; (pre_run_post)).
    17: (symF_go; (pre_run_post)).
    16: (symF_go; (pre_run_post)).
    15: (symF_go; (pre_run_post)).
    14: (symF_go; (pre_run_post)).
    13: (symF_go; (pre_run_post)).
    12: (symF_go; (pre_run_post)).
    11: (symF_go; (pre_run_post)).
    10: (symF_go; (pre_run_post)).
    9: (symF_go; (pre_run_post)).
    8: (symF_go; (pre_run_post)).
    7: (symF_go; (pre_run_post)).
    6: (symF_go; (pre_run_post)).
    5: (symF_go; (pre_run_post)).
    4: (symF_go; (pre_run_post)).
    3: (symF_go; (pre_run_post)).
    2: symF_cut_pins.
    6: (symF_go; (pre_run_post)).
    5: (symF_go; (pre_run_post)).
    4: (symF_go; (pre_run_post)).
    3: (symF_go; (pre_run_post)).
    2: (symF_go; (pre_run_post)).
    1: symF_cut_sc.
    27: (symF_go; (pre_run_post)).
    26: (symF_go; (pre_run_post)).
    25: (symF_go; (pre_run_post)).
    24: (symF_go; (pre_run_post)).
    23: (symF_go; (pre_run_post)).
    22: (symF_go; (pre_run_post)).
    21: (symF_go; (pre_run_post)).
    20: (symF_go; (pre_run_post)).
    19: (symF_go; (pre_run_post)).
    18: (symF_go; (pre_run_post)).
    17: (symF_go; (pre_run_post)).
    16: (symF_go; (pre_run_post)).
    15: (symF_go; (pre_run_post)).
    14: (symF_go; (pre_run_post)).
    13: (symF_go; (pre_run_post)).
    12: (symF_go; (pre_run_post)).
    11: (symF_go; (pre_run_post)).
    10: (symF_go; (pre_run_post)).
    9: (symF_go; (pre_run_post)).
    8: (symF_go; (pre_run_post)).
    7: (symF_go; (pre_run_post)).
    6: (symF_go; (pre_run_post)).
    5: (symF_go; (pre_run_post)).
    4: (symF_go; (pre_run_post)).
    3: (symF_go; (pre_run_post)).
    2: (symF_go; (pre_run_post)).
    1: (symF_go; (pre_run_post)).
    all: pre_run_post.
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IAMPB" G end.
    exists R'. split; [hms Hms|].
    fr_done Hfr.
  Qed.

End Pre.
End FXG.
