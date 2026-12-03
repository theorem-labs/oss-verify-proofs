(*          SPEED EDITION (proof only; statements unchanged): the placed ASan twin                               speed edits carried onto          's AU draft. *)
(*            (shared C5               , rules                ):                               ,                 11-15 text                            (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                              1 border Require(s) re-pointed at the twin's D17b/ texts, 8 line(s) changed; nothing else differs *)
(* DRAFT of the both twin (b3, seat of             ): NOT BUILT, NOT REVIEWED. Made by                   from the ASan template                  (md5         ) with the patch list                            (1 patches). The tables after CODELENS on the both image, the DISTS ends and the whole: td_bad / td_ok compose the both IbA_Tab7a.tab_dists_bad / tab_dists_ok (the BAD end stores the msg and the mode only; the accepted end reloads s11 and a2 from frames 176 / 112 and sets a7 / t3: lenpost's five registers); cl_tables drops the premise on x24 = &codes. td_bad and td_ok keep their words. The header's words are the template's and STALE. *)
(* ZIB_A, arm group TABLE (       ,           ): the tables after CODELENS, fourth part: from inflate_table(DISTS)'s
   return (drel): refused is "invalid distances set" (td_bad); built is mode = LEN, falling into LEN's arm at pcb_arm LEN
   (td_ok, lenpost); and the composition against back_tables_am from the loop's end (cl_tables).
   zlib 1.4 (                       ): the BAD end stores left back to frame 392 and reloads a2 = put from frame 296;
   LEN's arm is entered with s4 = (S + 108) >> 3 from frame 240, a2 = put and s10 = in(); cl_tables takes x24 = S + 1384
   for IbA_Cl18a.tl_call. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_TabFp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState Inftrees InftreesCoverage
  InflateFast InflateArms InfBack InflateGarbBase InflateInv InflateInvTab InflateInvDec InfBackClinv InfBackTabs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Callee6i.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require IbA_Sto6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbIn6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab0a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_TabMa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab7a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab9a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab11a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab12a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_TabFa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_TabIa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_FrSa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab13a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab16a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Cl2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_ClMa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_ClM3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Cl9a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Cl12a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Cl18a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Cl19a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Cl19b.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
(* A08 speed kit step 6 (            ): lia over Z arithmetic only, the full lia as fallback. is_arithD / keep_arithD =
              's is_arithZ / keep_arith (                     ) plus the \/ case. *)
Local Ltac is_arithD T :=
  lazymatch T with
  | ?A /\ ?B => is_arithD A; is_arithD B
  | ?A \/ ?B => is_arithD A; is_arithD B
  | @eq Z _ _ => idtac
  | ~ (@eq Z _ _) => idtac
  | Z.le _ _ => idtac
  | Z.lt _ _ => idtac
  | Z.ge _ _ => idtac
  | Z.gt _ _ => idtac
  end.
Local Ltac keep_arithD :=
  repeat match goal with
         | H : ?T |- _ =>
             lazymatch type of T with Prop => idtac end;
             tryif is_arithD T then fail else clear H
         end.
Local Ltac lia_k := first [ (keep_arithD; lia) | lia ].
Local Strategy opaque [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.inflate_table].

Lemma it_ret5_eq : forall r, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_ClM3a.it_ret5 r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_ret r.
Proof. intros [[[[a b] c] d] e]. reflexivity. Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
(* A08 speed kit step 6: D6A/ShadowSym.v's sh_rd / sh_sep word for word, `lia` -> `lia_k` (text-local). *)
Local Ltac sh_rd ::=
  lazymatch goal with
  | |- exists bs, rdn ?segs ?m (zw (?x / 2 ^ 3 + 2147450880)) 1 = Some bs /\ bytes_le_to_Z bs = 0 =>
      first [ match goal with
              | H : shz0 segs m ?P ?len |- _ => apply (sh0_rd segs m P len x H); lia_k
              end
            | match goal with
              | H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 segs m ?sp ?STK |- _ => apply (stk0_rd segs m sp STK x H); lia_k
              end ]
  end.
Local Ltac sh_sep ::=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + 2147450881 <= ?b \/ ?c <= ?x / 2 ^ 3 + 2147450880 =>
      first [ match goal with
              | Ha : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng ?a ?n |- _ => apply (sh_apart_sub a n a n x b c Ha Ha); lia_k
              end
            | match goal with
              | Ha : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng ?a ?n, Hb : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng ?b' ?m' |- _ => apply (sh_apart_sub a n b' m' x b c Ha Hb); lia_k
              end ]
  | |- ?c <= ?x / 2 ^ 3 + 2147450880 \/ ?x / 2 ^ 3 + 2147450881 <= ?b =>
      first [ match goal with
              | Ha : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng ?a ?n |- _ => apply (sh_apart_sub' a n a n x b c Ha Ha); lia_k
              end
            | match goal with
              | Ha : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng ?a ?n, Hb : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng ?b' ?m' |- _ => apply (sh_apart_sub' a n b' m' x b c Ha Hb); lia_k
              end ]
  end.

Section ClTabD3.
  Variable v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibcv.
  Hypothesis C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibctx v.
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis FP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbFp6a.IBFP v RNG.
  Variable HP : (word -> option byte) -> Prop.
  Hypothesis HP_mf : forall M M', HP M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ib_mframe v M M' -> HP M'.
  Context {SCR : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.franges}.
  Hypothesis ITC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_TabIa.itcall_ib v HP RNG SCR.
  Local Abbreviation FA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.fa_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_sp v)).
  Local Abbreviation S := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_S v).
  Local Abbreviation CP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_CP v).
  Local Abbreviation ZP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_ZP v).

  (* the facts the BAD and LEN walks of IbA_Tab7a's section T take *)
  Ltac t_ctx HM M :=
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4); pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bx_S v C) as (CS1 & CS2 & CS3);
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bx_ZP v C) as (CZ1 & CZ2 & CZ3); pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bx_NF v C) as (CN1 & CN2 & CN3);
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _);
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.fa_of_bounds (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_sp v)) as (Fa1 & Fa2); unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_SAVE in *;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bx_d_ZS v C) as DZS;
    assert (S47 : S + 7176 <= 2 ^ 47) by (clear - Am_S; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in Am_S; lia);
    assert (Z47 : ZP + 112 <= 2 ^ 47) by (clear - Am_Z; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in Am_Z; lia);
    assert (DS : S + 7176 <= FA \/ FA + 504 <= S);
    [ assert (P_ : forall x, S <= x < S + 7176 -> ~ (FA <= x < FA + (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_sp v - FA)));
      [ intros x Hx; pose proof (proj1 (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bx_d_sS v C x Hx))) as H_; lia
      | pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbIn6a.ptw_iv S 7176 FA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_sp v - FA) ltac:(lia) ltac:(lia) P_); lia ]
    | ];
    assert (DZF : ZP + 112 <= FA \/ FA + (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_sp v - FA) <= ZP);
    [ assert (P_ : forall x, ZP <= x < ZP + 112 -> ~ (FA <= x < FA + (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_sp v - FA)));
      [ intros x Hx; pose proof (proj1 (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bx_d_sZ v C x Hx))) as H_; lia
      | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbIn6a.ptw_iv ZP 112 FA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_sp v - FA) ltac:(lia) ltac:(lia) P_) ]
    | ];
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bm_fr _ _ _ _ HM) as Hfr; pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bm_sh _ _ _ _ HM) as (_ & _ & ZS & ZZ & _);
    assert (C184 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 208) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ZP + 48))) by tb_fs;
    assert (C192 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 200) 8 (ZP + 48)) by tb_fs;
    assert (C368 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 384) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 8))) by tb_fs;
    assert (C376 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 392) 8 (S + 8)) by tb_fs;
    assert (Cbad : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 280) 8 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.BAD) by tb_fs;
    assert (C472 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 472) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_NF v + 32)) by tb_fs;
    assert (HFA : 0 < FA < 2 ^ 59) by lia; assert (HS : 0 < S < 2 ^ 47) by lia;
    assert (HZ : 0 < ZP < 2 ^ 47) by lia; assert (HFN : 504 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_sp v - FA) by lia;
    assert (AmF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng FA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_sp v - FA)) by (clear - Am_F Fa1 Fa2; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng in *; lia);
    assert (N47 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_NF v + 64 <= 2 ^ 47) by (clear - Am_N; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_NFR in Am_N; lia);
    assert (HNF : 0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_NF v < 2 ^ 47) by lia;
    assert (ShZ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ZP + 48)) 1 0)
      by (apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowE1.shz0_cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M ZP 112); [lia | lia | lia | exact ZZ | lia]);
    assert (Sh8 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 8)) 1 0)
      by (apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowE1.shz0_cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M S 7176); [lia | lia | lia | exact ZS | lia]);
    assert (WZ : forall x : word, ZP + 48 <= bv_unsigned x < ZP + 56 -> M x <> None)
      by (intros y Hy; apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bm_map_Z _ _ _ _ HM); lia);
    assert (W8 : forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None)
      by (intros y Hy; apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bm_map_S _ _ _ _ HM); lia).

  (** IBMEM for DISTS's model state (dt_itw) from the call's (codes and work only; mode TABLE) *)
  Lemma ibmem_dtw : forall (bx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibst) (w1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) (I0 : Z) (M : word -> option byte) (rt nx db : Z) (tbl wk : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w1) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.TABLE ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.bset_w bx (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.wset_s w1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_work (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_codes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w1) tbl) wk))) I0 M ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.bset_w bx (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_ClM3a.dt_itw w1 (rt, tbl, nx, db, wk))) I0 M.
  Proof using C.
    intros bx w1 I0 M rt nx db tbl wk Hm HM.
    pose proof (ibmem_ws v C _ (dt_itw w1 (rt, tbl, nx, db, wk)) I0 M HM) as P.
    rewrite bset_w_twice in P. apply P; try reflexivity.
    apply (sf_same_nolen v _ _ _ (ibmem_sf v _ _ _ HM)); try reflexivity.
    rewrite b_w_bset. cbn [w_s wset_s is_mode iset_work iset_codes]. rewrite Hm. unfold TABLE, LEN. lia.
  Qed.

  (** DISTS refused: "invalid distances set" *)
  Lemma td_bad : forall (bx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Cl19b.drel v HP bx I0 R M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx)) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.TABLE ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_ret (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_ClM3a.dt_itr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_ClM3a.lt_itw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_ClM3a.lt_itr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx)))) <> 0 ->
    exists R' M', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Tab7a.tab_DR) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.pcb_disp) M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ib_mframe v M M'
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Cl19a.badpost v HP (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.bset_w bx (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_ClM3a.gobadw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.MSG_invalid_distances_set
                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_ClM3a.dt_itw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_ClM3a.lt_itw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_ClM3a.lt_itr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_ClM3a.dt_itr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_ClM3a.lt_itw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_ClM3a.lt_itr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx))))))) R' M'.
  Proof using C FP HP_mf.
    fp_ctx v C RNG FP.
    intros bx I0 R M HD Hm Hr1.
    destruct HD as (HM & HPM & HF & HV & TK & T2 & G10 & Hrt & C104 & C112 & C120 & C124 & C144 & Hlb & Hnx
                    & Hok).
    t_ctx HM M.
    pose proof HF as (F2 & F8 & F9 & F23 & F3 & F4). pose proof HV as (V25 & V21 & V24).
    pose proof TK as (T27 & T19 & CL & TF & Hlf & CPt & Hb & Hh & Hin).
    set (w := b_w bx) in *.
    destruct (lt_itr w) as [[[[rt tbl] nx] lb] wk] eqn:Er.
    set (w1 := lt_itw w (rt, tbl, nx, lb, wk)) in *.
    destruct (dt_itr w1) as [[[[rt2 tbl2] nx2] db] wk2] eqn:Er2.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_ret OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_tbl OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_table OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_bits OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_work fst snd] in *.
    assert (Hrt1 : rt2 = 1 \/ rt2 = -1) by lia.
    assert (E10 : getr R 10 = zw (rt2 mod 2 ^ 64))
      by (rewrite G10; destruct Hrt1 as [-> | ->]; apply bv_eq; vm_compute; reflexivity).
    assert (Rr : rt2 mod 2 ^ 64 <> 0 /\ 0 <= rt2 mod 2 ^ 64 < 2 ^ 64)
      by (split; [|split]; destruct Hrt1 as [-> | ->]; vm_compute; first [reflexivity | intros Hq; discriminate Hq]).
    destruct Rr as (Rr1 & Rr2).
    (* BOTH (b3): the refusal's leg sets t3 = 2 and reloads a7; it stores the msg and the mode only *)
    pose proof (tab_dists_bad M R FA S ZP (bc_sp v - FA) (bc_NF v)) as W. clA_feed W.
    specialize (W (rt2 mod 2 ^ 64)). clA_feed W.
    destruct W as (R1 & MS1 & R1_17 & R1_28 & FR1).
    assert (Hm1 : is_mode (w_s w1) = TABLE)
      by (unfold w1; cbn [lt_itw w_s wset_r wset_s is_mode iset_work iset_lenbits iset_next iset_lencode iset_codes];
          exact Hm).
    pose proof (ibmem_dtw bx w1 I0 M rt2 nx2 db tbl2 wk2 Hm1 HM) as HMd.
    destruct (ibmem_bad v C (bset_w bx (dt_itw w1 (rt2, tbl2, nx2, db, wk2))) I0 M
                (gobadw MSG_invalid_distances_set (dt_itw w1 (rt2, tbl2, nx2, db, wk2))) tab_msg_dists HMd
                ltac:(unfold tab_msg_dists; lia) eq_refl eq_refl eq_refl eq_refl eq_refl) as (HM1 & MF1).
    rewrite bset_w_twice in HM1.
    exists R1. eexists. split; [exact MS1|].
    split; [exact MF1|].
    unfold badpost. rewrite b_w_bset.
    split; [exists I0; exact HM1|].
    split; [exact (HP_mf M _ HPM MF1)|].
    split; [unfold IBHEAD; split; [unfold IBFIX; clA_keepr; exact HF|]; split; [exact R1_17 | exact R1_28]|].
    split.
    { unfold IBVARS. cbv zeta. unfold w1.
      cbn [gobadw dt_itw lt_itw w_r wset_s wset_c wset_r ir_hold ir_bits ir_have irset_ret].
      clA_keepr. split; [exact V25|]. split; [exact V21 | exact V24]. }
    match goal with |- cell _ _ _ _ ?x => replace x with (ir_left (w_r w)) by reflexivity end.
    apply cell_write_other; [apply cell_write_other; [exact CL | ..] | ..];
      rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia.
  Qed.

  (** DISTS built: mode = LEN, into LEN's arm *)
  Lemma td_ok : forall (bx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Cl19b.drel v HP bx I0 R M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx)) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.TABLE ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_ret (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_ClM3a.dt_itr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_ClM3a.lt_itw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_ClM3a.lt_itr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx)))) = 0 ->
    exists R' M', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Tab7a.tab_DR) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.pcb_arm OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.LEN)) M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ib_mframe v M M'
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Cl19a.lenpost v HP (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.bset_w bx (let w2 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_ClM3a.dt_itw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_ClM3a.lt_itw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_ClM3a.lt_itr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx)))
                                                   (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_ClM3a.dt_itr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_ClM3a.lt_itw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_ClM3a.lt_itr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx)))) in
                                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.wset_s w2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w2) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.LEN))) R' M'.
  Proof using C FP HP_mf.
    fp_ctx v C RNG FP.
    intros bx I0 R M HD Hm Hr0.
    destruct HD as (HM & HPM & HF & HV & TK & T2 & G10 & Hrt & C104 & C112 & C120 & C124 & C144 & Hlb & Hnx
                    & Hok).
    t_ctx HM M.
    pose proof HF as (F2 & F8 & F9 & F23 & F3 & F4). pose proof HV as (V25 & V21 & V24).
    pose proof TK as (T27 & T19 & CL & (T88 & T56 & T176 & T112) & Hlf & CPt & Hb & Hh & Hin).
    assert (HS9 : 0 <= Z.shiftr (S + 108) 3 < 2 ^ 64).
    { rewrite Z.shiftr_div_pow2 by lia. split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]. }
    assert (HS9b : 0 <= Z.shiftr (S + 136) 3 < 2 ^ 64).
    { rewrite Z.shiftr_div_pow2 by lia. split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]. }
    set (w := b_w bx) in *.
    destruct (lt_itr w) as [[[[rt tbl] nx] lb] wk] eqn:Er.
    set (w1 := lt_itw w (rt, tbl, nx, lb, wk)) in *.
    destruct (dt_itr w1) as [[[[rt2 tbl2] nx2] db] wk2] eqn:Er2.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_ret OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_tbl OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_table OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_bits OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_work fst snd] in *.
    subst rt2. pose proof (Hok eq_refl) as Hdb. clear Hok Hrt.
    (* BOTH (b3): the leg reloads s11 and a2 from the arm's spills (frames 176 / 112), sets t3 = 2 and a7 *)
    pose proof (tab_dists_ok M R FA S ZP (bc_sp v - FA) (bc_NF v)) as W. clA_feed W.
    specialize (W (Z.shiftr (S + 108) 3) (Z.shiftr (S + 136) 3)). clA_feed W.
    destruct W as (R1 & MS1 & R1_27 & R1_12 & R1_17 & R1_28 & FR1).
    clear DZS DZF.
    set (M1 := wbytes M (zw (S + 8)) (Z_to_le_bytes 4 LEN)) in *.
    assert (MF1 : ib_mframe v M M1) by (subst M1; clA_mfr 3).
    assert (CK1 : forall a k x, 0 <= a -> a + Z.of_nat k <= 2 ^ 64 -> (a + Z.of_nat k <= S + 8 \/ S + 12 <= a) ->
                    cell s6a_segs M a k x -> cell s6a_segs M1 a k x).
    { intros a k x Ha0 Ha1 D Cx. subst M1. apply cell_write_other; [exact Cx | ..]; rewrite ?length_Z_to_le_bytes;
        cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; clear - Ha0 Ha1 D HS S47; lia. }
    assert (Hm1 : is_mode (w_s w1) = TABLE)
      by (unfold w1; cbn [lt_itw w_s wset_r wset_s is_mode iset_work iset_lenbits iset_next iset_lencode iset_codes];
          exact Hm).
    set (w2 := dt_itw w1 (0, tbl2, nx2, db, wk2)) in *.
    set (wf := wset_s w2 (iset_mode (w_s w2) LEN)).
    assert (HMf : IBMEM v (bset_w bx wf) I0 M1).
    { pose proof (ibmem_sf v _ _ _ HM) as SF. rewrite b_w_bset in SF.
      destruct SF as (Smode & Slast & Sws & Swh & Swp & Swin & Stabs & Sarrs).
      pose proof (ibmem_sstore v (bset_w bx (wset_s w1 (iset_work (iset_codes (w_s w1) tbl2) wk2))) wf I0 M M1 C HM)
        as P.
      rewrite bset_w_twice in P. apply P;
        [| | | | (unfold wf, w2, w1; rewrite ?b_w_bset;
                  cbn [w_r w_c wset_s wset_r dt_itw lt_itw ir_put ir_next ir_have ic_input irset_ret]; reflexivity) ..].
      - intros x Hx. subst M1. apply wbytes_grows, Hx.
      - intros x X1 X2. subst M1. apply wbytes_inside; rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; [clear - HS S47; lia | clear - HS S47; lia |].
        intros Hx. apply X1. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hx. lia.
      - unfold ib_sfields. unfold wf, w2, w1.
        cbn [w_s wset_s wset_r dt_itw lt_itw is_mode is_last is_wsize is_whave is_window is_lencode is_distcode
             is_lenbits is_distbits is_codes is_next iset_mode iset_work iset_distbits iset_next iset_distcode iset_codes
             iset_lenbits iset_lencode].
        split; [subst M1; apply cell_write_same; unfold LEN; lia|].
        split; [apply CK1; [lia | lia | lia | exact Slast]|].
        split; [apply CK1; [lia | lia | lia | exact Sws]|].
        split; [apply CK1; [lia | lia | lia | exact Swh]|].
        split; [apply CK1; [lia | lia | lia | exact Swp]|].
        split; [pose proof (bx_W v C) as (CW1 & CW2 & CW3); pose proof (bx_d_SW v C) as DSW;
                subst M1; apply cells_write_other; [exact Swin | ..]; rewrite ?length_Z_to_le_bytes;
                cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; clear - CW1 CW2 CW3 DSW HS S47; lia|].
        split.
        { intros _. cbn [ib_codeptr].
          split; [apply CK1; [lia | lia | lia | rewrite Z.mul_0_r, Z.add_0_r; exact C104]|].
          split; [apply CK1; [lia | lia | lia | exact C112]|].
          split; [apply CK1; [lia | lia | lia | exact C120]|].
          split; [apply CK1; [lia | lia | lia | exact C124]|].
          intros o Eo. destruct Sarrs as (_ & _ & _ & _ & _ & Cc & _). subst M1.
          apply cells_write_other; [exact Cc | ..]; tb_len. }
        subst M1. apply (ibarrs_wbytes v); [lia | lia | lia | tb_len | tb_len | tb_len |].
        (*           (A08 helper, proof only): `exact Sarrs` compared the goal's state with Sarrs's state as whole
           records (they differ in is_mode), 80-102 s here and in the Qed. ibarrs reads five fields only: carry Sarrs by
           ibarrs_same, each field equality closed after cbn normalizes both projections. *)
        refine (ibarrs_same v _ _ _ _ _ _ _ _ Sarrs).
        all: unfold w1; cbn [is_lens is_work is_codes is_wnext is_sane w_s wset_s wset_r dt_itw lt_itw
                             iset_mode iset_work iset_codes iset_lencode iset_lenbits iset_next iset_distcode
                             iset_distbits]; reflexivity.
      - destruct (bm_zs _ _ _ _ HM) as ((ma & Cm) & _). exists ma. pose proof (bx_d_ZS v C) as DZ'.
        apply CK1; [clear - CZ1; lia | clear - CZ2; lia | clear - DZ' HS S47; lia | exact Cm]. }
    exists R1, M1. split; [exact MS1|]. split; [exact MF1|].
    unfold lenpost. rewrite b_w_bset.
    split; [exists I0; exact HMf|]. split; [exact (HP_mf M M1 HPM MF1)|].
    split; [unfold IBFIX; clA_keepr; exact HF|].
    split.
    { unfold IBVARS. cbv zeta. unfold wf, w2, w1.
      cbn [w_r wset_s wset_r dt_itw lt_itw ir_hold ir_bits ir_have irset_ret]. clA_keepr.
      split; [exact V25|]. split; [exact V21 | exact V24]. }
    split; [unfold wf; cbn [w_s wset_s is_mode iset_mode]; reflexivity|].
    unfold wf, w2, w1. cbn [w_r w_c wset_s wset_r dt_itw lt_itw ir_left ir_hold ir_bits ir_have ir_next irset_ret].
    split; [exact R1_27|]. split; [clA_keepr; exact T19|]. split; [exact R1_12|].
    split; [exact R1_17|]. split; [exact R1_28|].
    split; [apply CK1; [lia | lia | lia | exact CL]|].
    split; [exact Hlf|]. split; [exact Hb|]. split; [exact Hh | exact Hin].
  Qed.

  (** from the loop's end, against back_tables_am *)
  Lemma cl_tables : forall (bx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Cl9a.cle v HP bx I0 R M ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_nlen (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx)) + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_ndist (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx)) <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx)) ->
    exists R' M' pc', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Cl2a.cl_E) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pc') M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_FrSa.ib_mframeS v SCR M M'
      /\ match OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.back_tables_am (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx) with
         | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ARun _ w' => (pc' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.pcb_disp /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Cl19a.badpost v HP (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.bset_w bx w') R' M')
                        \/ (pc' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.pcb_arm OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.LEN /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Cl19a.lenpost v HP (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.bset_w bx w') R' M')
         | _ => False
         end.
  Proof using C FP HP_mf ITC.
    fp_ctx v C RNG FP.
    intros bx I0 R M HE Hge.
    pose proof HE as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HI & Hm & _).
    assert (Hnb : is_mode (w_s (b_w bx)) <> BAD) by (rewrite Hm; unfold TABLE, BAD; lia).
    destruct (Z.eq_dec (arr_get (is_lens (w_s (b_w bx))) 256) 0) as [He0|He1].
    - rewrite (tables_noeob (b_w bx) Hnb He0).
      destruct (tl_eob v C RNG FP HP HP_mf bx I0 R M HE He0) as (R1 & M1 & MS & MF & BP).
      exists R1, M1, pcb_disp. split; [exact MS|]. split; [exact (ib_mframeS_of v SCR _ _ MF)|]. left. split; [reflexivity | exact BP].
    - destruct (tl_call v C RNG FP HP HP_mf ITC bx I0 R M HE Hge He1) as (R2 & M2 & MS2 & MF2 & HL).
      destruct (Z.eq_dec (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_ret (lt_itr (b_w bx))) 0) as [Hr0|Hr1].
      + destruct (td_call v C RNG FP HP HP_mf ITC bx I0 R2 M2 HL Hm HI Hge Hr0) as (R3 & M3 & MS3 & MF3 & HD).
        destruct (Z.eq_dec (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_ret (dt_itr (lt_itw (b_w bx) (lt_itr (b_w bx))))) 0) as [Hd0|Hd1].
        * rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_ClM3a.tables_ok (b_w bx) Hnb He1
                     ltac:(rewrite it_ret5_eq; exact Hr0) ltac:(rewrite it_ret5_eq; exact Hd0)).
          destruct (td_ok bx I0 R3 M3 HD Hm Hd0) as (R4 & M4 & MS4 & MF4 & LP).
          exists R4, M4, (pcb_arm LEN).
          split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS2 (mstepsF_trans s6a_segs RNG _ _ _ MS3 MS4))|].
          split; [exact (ib_mframeS_trans v SCR _ _ _ MF2 (ib_mframeS_trans_r v SCR _ _ _ MF3 MF4))|].
          right. split; [reflexivity | exact LP].
        * rewrite (tables_dbad (b_w bx) Hnb He1 ltac:(rewrite it_ret5_eq; exact Hr0)
                     ltac:(rewrite it_ret5_eq; exact Hd1)).
          destruct (td_bad bx I0 R3 M3 HD Hm Hd1) as (R4 & M4 & MS4 & MF4 & BP).
          exists R4, M4, pcb_disp.
          split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS2 (mstepsF_trans s6a_segs RNG _ _ _ MS3 MS4))|].
          split; [exact (ib_mframeS_trans v SCR _ _ _ MF2 (ib_mframeS_trans_r v SCR _ _ _ MF3 MF4))|].
          left. split; [reflexivity | exact BP].
      + rewrite (tables_lbad (b_w bx) Hnb He1 ltac:(rewrite it_ret5_eq; exact Hr1)).
        destruct (tl_bad v C RNG FP HP HP_mf bx I0 R2 M2 HL Hm Hr1) as (R3 & M3 & MS3 & MF3 & BP).
        exists R3, M3, pcb_disp. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3)|].
        split; [exact (ib_mframeS_trans_r v SCR _ _ _ MF2 MF3)|]. left. split; [reflexivity | exact BP].
  Qed.
End ClTabD3.
End FXG.
