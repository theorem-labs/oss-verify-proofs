(*                                (                  ,                    , the Bt family lead;            row D6A/BtSepA,
                        ,        as a helper kit: proof helpers only, no existing statement changed, no `::=`, no zify flag):
   D17b/DUAU/Tr2/D6A/BtSepA.v, the Bt family's SEPARATION KIT (                  3b). It Requires D6A/BtA_1 (599e87c9), whose
   statement-free helper lemmas apz_in2 / apz_in2' / shpt_sep / shsh_sep / sh_top_bnd / bnd_pack + mk_bnd it uses, and EXPORTS
   BtA_1's text-local Ltacs word for word (only `Local ` dropped): zbase (the head of a sum), blia / clia (lia over the
   bnd_pack fact BND, the whole-context lia as blia's fallback; clia none), slin, sep_apz (an apz fact over the goal's bases,
   either orientation), sep_sh (the shadow forms x / 2 ^ 3 + SHB by shsh_sep / shpt_sep over amem_rng facts), sep_fast, sh_top,
   sto_fast (a store obligation by the mapped facts, the cleared lia first), and br_fwd_rec2 / br_fwd2 / peel (br_fwdT that stops
   at a given inner memory, for 8-store sentences). USE: add `sep_fast` to the side closer (after `assumption`); assert the
   derived facts over the EXACT bases your goals use (the dispatch is syntactic); pose BND := mk_bnd (conj <bounds>) for blia;
   try the kit before symF_go's symex_auto on a cut separation goal. Measured on BtA_1: 583 -> 58 s (                 ). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout FillWinMem TreeMem BitsModel BitsModel2 MemFill
  RomRead TreesRod BitsLib BuildTreeLib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees LmatchModel FillWinModel TreeModel SendModel TreesTab BuildTreeModel GenBitlenModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRodA6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TreesApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DKBase6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A Require SymSplitF6a.   (*                             's open-assert form of symexF (placed, statement-free, image-free), qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require BuildTree6u_1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import BtA_1.
Import ListNotations.
Local Open Scope Z_scope.

Ltac zbase v := lazymatch v with ?u + _ => zbase u | ?u - _ => zbase u | _ => v end.
Ltac blia :=
  first [ match goal with B : bnd_pack _ |- _ => clear - B; unfold bnd_pack in B; lia end | lia ].
Ltac clia := match goal with B : bnd_pack _ |- _ => clear - B; unfold bnd_pack in B; lia end.
Ltac slin := first [ apply Z.le_refl | blia ].
Ltac sep_apz :=
  try unfold dsl_SIZE;
  lazymatch goal with
  | |- ?e <= ?y \/ ?f <= ?x =>
      let bx := zbase x in let bY := zbase y in
      first [ match goal with H : apz ?a _ ?b _ |- _ =>
                let ba := zbase a in let bb := zbase b in
                constr_eq ba bx; constr_eq bb bY;
                eapply (apz_in2 _ _ _ _ _ _ _ _ H); slin end
            | match goal with H : apz ?b _ ?a _ |- _ =>
                let ba := zbase a in let bb := zbase b in
                constr_eq ba bx; constr_eq bb bY;
                eapply (apz_in2' _ _ _ _ _ _ _ _ H); slin end ]
  end.
Ltac sep_sh :=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + _ <= ?b / 2 ^ 3 + _ \/ _ =>
      let bx := zbase x in
      match goal with H : apz ?a _ ?b' _ |- _ =>
        constr_eq b' b; let ba := zbase a in constr_eq ba bx;
        eapply (shsh_sep _ _ _ _ _ _ _ _ H); [slin | assumption | slin | reflexivity | reflexivity] end
  | |- ?x / 2 ^ 3 + _ <= ?y \/ _ =>
      let bx := zbase x in let bY := zbase y in
      match goal with Ha : amem_rng ?a _ |- _ =>
        let ba := zbase a in constr_eq ba bx;
        match goal with Hb : amem_rng ?b _ |- _ =>
          let bb := zbase b in constr_eq bb bY;
          eapply (shpt_sep _ _ _ _ _ _ _ _ _ Ha Hb); [slin | slin | slin | reflexivity | reflexivity] end end
  end.
Ltac sep_fast := first [ sep_sh | sep_apz ].
Ltac sh_top := eapply sh_top_bnd; [lia | lia | reflexivity | reflexivity].
Ltac sto_fast :=
  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.symex_store_ok; [blia | blia | lia |];
  let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx;
  first [ match goal with W : forall y : word, _ -> ?m y <> None |- ?m' x <> None =>
            apply W; match goal with B : bnd_pack _ |- _ => clear - Hx B; unfold bnd_pack in B; lia end end
        | match goal with W : forall y : word, _ -> ?m y <> None |- ?m' x <> None => apply W; lia end ].
Ltac br_fwd_rec2 HB Mstop M ks oth :=
  tryif constr_eq M Mstop then (let H := fresh "HBT" in pose proof HB as H)
  else
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      lazymatch ks with
      | ?k :: ?rest =>
          br_fwd_rec2 HB Mstop M1 rest oth;
          lazymatch goal with
          | H1 : BR ?sg ?AL ?AD ?AB ?F ?mem0 ?S ?p ?PBL M1 (bt_upd _ _ _ _ _ _ _ _ _ _ _ _),
            HL : BRH ?F ?S ?p ?PBL, HFS : sub_franges ?F ?S dsl_SIZE |- _ =>
              let H2 := fresh "HBT" in
              lazymatch k with
              | KOther =>
                  pose proof (BRT_other sg AL AD AB F mem0 S p PBL HL _ _ M1 _ _ _ _ _ _ _ _ _ _ a bs H1) as H2;
                  specialize (H2 ltac:(oth) ltac:(oth) ltac:(oth) ltac:(oth) ltac:(oth))
              | _ => lazymatch bs with Z_to_le_bytes _ ?v => brT_one H1 H2 sg F mem0 S p PBL HL HFS M1 a v k end
              end;
              clear H1
          end
      end
  end.
Ltac br_fwd2 HB Mstop M ks oth :=
  let ksr := eval cbv beta iota zeta delta [List.rev List.app] in (List.rev ks) in
  br_fwd_rec2 HB Mstop M ksr oth.
Ltac peel k M :=
  lazymatch k with 0%nat => M | Datatypes.S ?k' => lazymatch M with wbytes ?M1 _ _ => peel k' M1 end end.
