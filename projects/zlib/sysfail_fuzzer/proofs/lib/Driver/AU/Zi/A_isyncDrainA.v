(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState InflateSync.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Stdio.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require A_u16.                            
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShadowKitA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_flag.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Zi Require ZiSyncLemP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_iinitFS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_isyncLoopA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import A_iendFS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

Local Ltac sh_atx E X B a k :=
  replace (Z.shiftr a 3 + 2147450880) with (X + k)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; symmetry; apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_iendFS.shb_off B); [Z.div_mod_to_equations;lia | lia | exact E' | lia | lia]).
Local Ltac sh_rd H k := A_u16.shz_rd H k.
Lemma nshz_alI : forall P len, P mod 8 = 0 -> 0 <= P -> len mod 8 = 0 -> 0 < len -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz P len = Z.to_nat (len / 8).
Proof.
  intros P len HP HP0 HL HL0. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  f_equal. Z.div_mod_to_equations. lia.
Qed.

Lemma zx32_litI : forall x, 0 <= x < 2^32 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.zx32 (Z_to_bv 64 x) = Z_to_bv 64 x.
Proof. intros x Hx. unfold zx32. rewrite unsigned_lit by lia. rewrite Z.mod_small by lia. reflexivity. Qed.

Lemma land_m8I : forall b, 0 <= b < 2^64 -> Z.land b 18446744073709551608 = 8 * (b / 8).
Proof.
  intros b Hb.
  replace 18446744073709551608 with (Z.land (Z.ones 64) (Z.lnot (Z.ones 3))) by reflexivity.
  rewrite Z.land_assoc, Z.land_ones by lia. rewrite Z.mod_small by lia.
  rewrite <- Z.ldiff_land, Z.ldiff_ones_r by lia.
  rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia. change (2^3) with 8. lia.
Qed.



Definition drain_postA (mode bits hold have : Z) : Z * Z * Z * Z :=
  if mode =? OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.SYNC then (mode, hold, bits, have)
  else (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.SYNC, Z.shiftr hold bits, 0,
        fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateSync.syncsearch 0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Zi.ZiSyncLemP.drain_bytes (Z.shiftr hold (bits mod 8)) (Z.to_nat (bits / 8))))).

Lemma bvland8I : forall x, Z_to_bv 8 (Z.land x 255) = Z_to_bv 8 x.
Proof.
  intros x. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change 255 with (Z.ones 8). rewrite Z.land_ones by lia. apply Zmod_mod.
Qed.

Lemma rw_cells_bytesI : forall segs m A cs, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells segs m A cs -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at segs m A (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_bytes cs).
Proof. intros segs m A cs [[_ H] _]. exact H. Qed.

Lemma bytes_at_prefixI : forall segs m A l1 l2, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at segs m A (l1 ++ l2) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at segs m A l1.
Proof. intros segs m A l1 l2 H. apply bytes_at_app in H. exact (proj1 H). Qed.

Local Ltac showg := match goal with |- ?G => idtac "GOAL:" G end.


Local Ltac bnorm :=
  repeat match goal with
  | |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.sx32 (Z_to_bv 64 ?v)] => rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Stdio_pure.sx32_small v) by lia
  | |- context [bv_swrap 32 ?v] => rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Zi.ZiSyncLemP.swrap32_small v) by lia
  | |- context [bv_unsigned (Z_to_bv 64 ?v)] => rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.unsigned_lit v) by lia
  end.
Local Ltac bnormH H :=
  repeat match type of H with
  | context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.sx32 (Z_to_bv 64 ?v)] => rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Stdio_pure.sx32_small v) in H by lia
  | context [bv_swrap 32 ?v] => rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Zi.ZiSyncLemP.swrap32_small v) in H by lia
  | context [bv_unsigned (Z_to_bv 64 ?v)] => rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.unsigned_lit v) in H by lia
  end.
 
Local Ltac at_pc v :=
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF _ _ _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS _ _ ?pc _ _ _ _) =>
      let u := eval vm_compute in (bv_unsigned pc) in
      tryif constr_eq u v then idtac else fail 1 "at_pc: the pc is" u "not" v
  end.
 
Local Ltac rend CHB EN :=
  bnorm; bnormH CHB; unfold bv_ltu; bnorm;
  let KX := fresh "KX" in
  if_cases KX; zify_cond KX; try (exfalso; clear - KX EN; lia).


Local Ltac rmid SZS :=
  sh_rd SZS 12; zstep; zstep; rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.le1_Z; mem_after_store; zstep; if_false; zstep; zstep;
  sh_rd SZS 13; zstep; rewrite ?(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_flag.sxb_small 0) by lia; zstep; if_false; zstep; zstep; zstep; zstep; zstep.
 
Local Ltac bs_side BB BLN RSB :=
  first [ exact BB
        | apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Zi.ZiSyncLemP.drain_bytes_range
        | reflexivity
        | (intros _; rewrite BLN; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact RSB| lia| lia])
        | (rewrite ?BLN; lia) ].
Section DrainA.
  Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.

  

  Definition isync_drainA : Prop :=
    forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (FR : bvmap 5 word) (fc : bv 32) (Q : machine_state -> Prop) (m : mem)
           (S SB mode bits hold have : Z) (c0 c1 c2 c3 : byte)
           (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
            : word),
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m ->
       
      S mod 16 = 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng S 7176 -> 0 < S ->
      SB mod 16 = 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng SB 40 -> 0 < SB -> (S + 7176 <= SB \/ SB + 40 <= S) ->
       
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (S + 8) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (wz mode)] -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (S + 96) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (wz hold); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (wz bits)] ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (S + 156) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (wz have)] ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (SB + 36) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C1 c0; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C1 c1; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C1 c2; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C1 c3] ->
       
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m S 7176 ->
       
      16180 <= mode <= 16211 -> 0 <= bits < 40 -> 0 <= hold < 2 ^ bits -> 0 <= have < 2 ^ 32 ->
       
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG S 7176 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of S) 897 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (SB + 36) 4 ->
       
      (forall (mX : mem) (y5 y6 y7 y12 y13 y15 y16 y17 : word),
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(SB + 36, SB + 40); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] m mX ->
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m mX -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS mX ->
         (let '(md, hd, bt, hv) := drain_postA mode bits hold have in
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS mX (S + 8) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (wz md)] /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS mX (S + 96) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (wz hd); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (wz bt)]
          /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS mX (S + 156) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (wz hv)] /\ 0 <= hv < 2 ^ 32) ->
         Q (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR x1 (wz SB) x3 x4 y5 y6 y7 x8 x9 x10 x11 y12 y13 x14 y15 y16 y17 x18 (wz (S + 8)) (wz S)
                    (wz 2147450880) x22 (wz (Z.shiftr (S + 8) 3 + 2147450880)) x24 x25 x26 x27 x28 x29 x30 x31)
               FR (Z_to_bv 64 (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflateSync + 0x368))) fc None mX (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS))) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q
        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR x1 (wz SB) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 (wz S) (wz 2147450880) x22 x23
                 x24 x25 x26 x27 x28 x29 x30 x31)
            FR (Z_to_bv 64 (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflateSync + 0x164))) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS)).

  

  Lemma drain_n4A :
    forall (RNG : footprint),
    forall (FR : bvmap 5 word),
    forall (fc : bv 32),
    forall (Q : machine_state -> Prop),
    forall (m : mem),
    forall (S SB mode bits hold have : Z),
    forall (c0 c1 c2 c3 : byte),
    forall (x1 x3 x4 x8 x9 x10 x11 x14 x18 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    forall (m0 m2 : mem),
    forall (MI : mem_inv psegsAUS m2),
    forall (S16 : S mod 16 = 0),
    forall (SM : 0 <= S /\ S + 7176 <= 2147450880 \/ 17594333495296 <= S /\ S + 7176 <= 2 ^ 47),
    forall (S0 : 0 < S),
    forall (SB16 : SB mod 16 = 0),
    forall (SBM : 0 <= SB /\ SB + 40 <= 2147450880 \/ 17594333495296 <= SB /\ SB + 40 <= 2 ^ 47),
    forall (SB0 : 0 < SB),
    forall (APSB : S + 7176 <= SB \/ SB + 40 <= S),
    forall (CHV : rw_cells psegsAUS m2 (S + 156) [C4 (wz have)]),
    forall (CBUF : rw_cells psegsAUS m2 (SB + 36) [C1 c0; C1 c1; C1 c2; C1 c3]),
    forall (SVS : Z),
    forall (SZS : u8ro psegsAUS m2 SVS (repeat (Z_to_bv 8 0) 897)),
    forall (RMD : 16180 <= mode <= 16211),
    forall (RBT : 0 <= bits < 40),
    forall (RHD : 0 <= hold < 2 ^ bits),
    forall (RHV : 0 <= have < 2 ^ 32),
    forall (RS : rng RNG S 7176),
    forall (RSS : rng RNG SVS 897),
    forall (RSB : rng RNG (SB + 36) 4),
    forall (K : forall (mX : mem) (y5 y6 y7 y12 y13 y15 y16 y17 : word), munch [(SB + 36, SB + 40); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] m mX -> wmono psegsAUS m mX -> mem_inv psegsAUS mX -> (let '(md, hd, bt, hv) := drain_postA mode bits hold have in rw_cells psegsAUS mX (S + 8) [C4 (wz md)] /\ rw_cells psegsAUS mX (S + 96) [C8 (wz hd); C4 (wz bt)] /\ rw_cells psegsAUS mX (S + 156) [C4 (wz hv)] /\ 0 <= hv < 2 ^ 32) -> Q (MS (mkR x1 (wz SB) x3 x4 y5 y6 y7 x8 x9 x10 x11 y12 y13 x14 y15 y16 y17 x18 (wz (S + 8)) (wz S) (wz 2147450880) x22 (wz ((Z.shiftr (S + 8) 3) + 2147450880)) x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_inflateSync + 0x368))) fc None mX (seg_rom psegsAUS))),
    forall (SVSB : 2147450880 <= SVS /\ SVS + 897 <= 17594333495296),
    forall (HN897 : Z.of_nat (length (repeat (Z_to_bv 8 0) 897)) = 897),
    forall (ESVS : id (SVS = (Z.shiftr S 3) + 2147450880)),
    forall (MU : munch [(SB + 36, SB + 40); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] m m2),
    forall (WM : wmono psegsAUS m m2),
    forall (ESP1 : SVS + 1 = (Z.shiftr (S + 8) 3) + 2147450880),
    forall (RD : ov_read_bytes psegsAUS m (wa (SVS + 1)) 1 = Some [Z_to_bv 8 0]),
    forall (KS : mode <> 16211),
    forall (CMD : rw_cells psegsAUS m2 (S + 8) [C4 (wz 16211)]),
    forall (RD0 : ov_read_bytes psegsAUS m0 (wa (SVS + 13)) 1 = Some [Z_to_bv 8 0]),
    forall (RD1 : ov_read_bytes psegsAUS m0 (wa (SVS + 12)) 1 = Some [Z_to_bv 8 0]),
    forall (h : Z),
    forall (Eh : h = (Z.shiftr hold (bits mod 8))),
    forall (CHB : rw_cells psegsAUS m2 (S + 96) [C8 (wz h); C4 (wz (8 * 4))]),
    forall (EH8 : Z.shiftr (Z.land hold 18446744073709551615) (Z.land (Z.land bits 7) 63) = h),
    forall (HH : 0 <= h < 2 ^ 40),
    forall (KB0 : 7 < bits),
    forall (EN : bits / 8 = 4),
    evtF psegsAUS RNG Q (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some x31) TEmpty) (Some (wz (SVS + 13))) TEmpty) (Some (wz (8 * 4))) (TNode TEmpty (Some (wz (SVS + 1))) TEmpty)) (Some x3) (TNode (TNode TEmpty (Some (wz (S + 8))) TEmpty) (Some x11) (TNode TEmpty (Some x27) TEmpty))) (Some x1) (TNode (TNode (TNode TEmpty (Some (wz bits)) TEmpty) (Some x9) (TNode TEmpty (Some x25) TEmpty)) (Some (wz h)) (TNode (TNode TEmpty (Some (wz 2147450880)) TEmpty) (Some (wz (S + 96))) (TNode TEmpty (Some x29) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some (wz (SVS + 12))) TEmpty) (Some x8) (TNode TEmpty (Some x24) TEmpty)) (Some x4) (TNode (TNode TEmpty (Some (wz S)) TEmpty) (Some (wz (S + 104))) (TNode TEmpty (Some x28) TEmpty))) (Some (wz SB)) (TNode (TNode (TNode TEmpty (Some x18) TEmpty) (Some x10) (TNode TEmpty (Some x26) TEmpty)) (Some (wz 7)) (TNode (TNode TEmpty (Some x22) TEmpty) (Some x14) (TNode TEmpty (Some x30) TEmpty))))) FR (wz (addr! (AddrAUS.f_inflateSync + 0x1ec))) fc None m2 (seg_rom psegsAUS)).
  Proof.
    intros RNG FR fc Q m S SB mode bits hold have c0 c1 c2 c3 x1 x3 x4 x8 x9 x10 x11 x14 x18 x22 x24 x25 x26 x27 x28 x29 x30 x31 m0 m2 MI S16 SM S0 SB16 SBM SB0 APSB CHV CBUF SVS SZS RMD RBT RHD RHV RS RSS RSB K SVSB HN897 ESVS MU WM ESP1 RD KS CMD RD0 RD1 h Eh CHB EH8 HH KB0 EN.
      

      (sh_rd SZS 12; zstep; zstep; if_false; zstep; zstep; zstep).
      (sh_rd SZS 13; zstep; rewrite ?(sxb_small 0) by lia;
            zstep; rewrite ShadowKitA.le1_Z; mem_after_store; zstep; if_false; zstep; zstep; zstep; zstep; zstep).
      rend CHB EN.
      at_pc (addr! (AddrAUS.f_inflateSync + 0x220)). rmid SZS. rend CHB EN.
      at_pc (addr! (AddrAUS.f_inflateSync + 0x250)). rmid SZS. rend CHB EN.
       
      at_pc (addr! (AddrAUS.f_inflateSync + 0x280)). rmid SZS. rend CHB EN. at_pc (addr! (AddrAUS.f_inflateSync + 0x2b0)). zstep. zstep.
      all: at_pc (addr! (AddrAUS.f_inflateSync + 0x2ec)).
      

      all: (zstep; zstep; zstep; sh_atx ESVS SVS S (S + 156) 19; sh_rd SZS 19; zstep; rewrite ?(sxb_small 0) by lia;
            zstep; if_false; zstep; zstep; zstep; zstep; zstep).
      all: at_pc (addr! (AddrAUS.f_inflateSync + 0x314)).
      all: bnormH CHB.
       
      all: lazymatch type of EN with _ = ?k => let n := eval vm_compute in (Z.to_nat k) in
             assert (ENN : Z.to_nat (bits / 8) = n) by (rewrite EN; reflexivity) end.
      all: lazymatch type of ENN with _ = ?n => set (bl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Zi.ZiSyncLemP.drain_bytes h n) end.
      all: lazymatch type of EN with _ = ?k => assert (BLN : ZIface.zlength bl = k)
             by (unfold bl; rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Zi.ZiSyncLemP.drain_bytes_len; reflexivity) end.
      all: lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
             assert (BB : bytes_at psegsAUS mm (SB + 36) (to_bytes bl))
               by (unfold bl, to_bytes; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Zi.ZiSyncLemP.drain_bytes map]; rewrite ?bvland8I;
                   rewrite ?Z.shiftr_shiftr by lia;
                   apply rw_cells_bytesI in CBUF; cbn [cells_bytes cbytes app] in CBUF;
                   eapply bytes_at_prefixI; exact CBUF) end.
      all: lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
             eapply (A_isyncLoopA.bsearch_loopA) with (m := mm) (B := SB + 36) (bl := bl) (j := 0) (g := 0) end.
      all: try bs_side BB BLN RSB.
       
      all: intros G N y6 y7 KG.
      all: (zstep; zstep; sh_atx ESVS SVS S (S + 156) 19; sh_rd SZS 19; zstep; rewrite ?(sxb_small 0) by lia; zstep;
            if_false; zstep; apply evtF_done).
      all: rewrite ESP1.
      all: eapply K; [exact MU| exact WM| exact MI| ].
      all: unfold drain_postA; rewrite (proj2 (Z.eqb_neq mode InflateState.SYNC)) by (unfold InflateState.SYNC; lia).
      all: assert (EG : fst (InflateSync.syncsearch 0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Zi.ZiSyncLemP.drain_bytes (Z.shiftr hold (bits mod 8))
                                                         (Z.to_nat (bits / 8)))) = G)
             by (rewrite ENN, <- Eh; unfold InflateSync.syncsearch; unfold bl in KG; cbn [skipn Z.to_nat] in KG;
                 rewrite KG; reflexivity).
      all: rewrite EG.
      all: lazymatch type of CHB with rw_cells _ _ _ [C8 (Z_to_bv 64 ?v); _] =>
             replace (Z.shiftr hold bits) with v
               by (rewrite Eh, ?Z.shiftr_shiftr by lia; f_equal; pose proof (Z.div_mod bits 8 ltac:(lia)); lia) end.
      all: pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Zi.ZiSyncLemP.ss_loop_range _ _ _ _ _ KG ltac:(lia)) as GR.
      all: (refine (conj CMD (conj CHB (conj CHV _))); lia).
  Qed.

  

  Lemma drain_n3A :
    forall (RNG : footprint),
    forall (FR : bvmap 5 word),
    forall (fc : bv 32),
    forall (Q : machine_state -> Prop),
    forall (m : mem),
    forall (S SB mode bits hold have : Z),
    forall (c0 c1 c2 c3 : byte),
    forall (x1 x3 x4 x8 x9 x10 x11 x14 x18 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    forall (m0 m2 : mem),
    forall (MI : mem_inv psegsAUS m2),
    forall (S16 : S mod 16 = 0),
    forall (SM : 0 <= S /\ S + 7176 <= 2147450880 \/ 17594333495296 <= S /\ S + 7176 <= 2 ^ 47),
    forall (S0 : 0 < S),
    forall (SB16 : SB mod 16 = 0),
    forall (SBM : 0 <= SB /\ SB + 40 <= 2147450880 \/ 17594333495296 <= SB /\ SB + 40 <= 2 ^ 47),
    forall (SB0 : 0 < SB),
    forall (APSB : S + 7176 <= SB \/ SB + 40 <= S),
    forall (CHV : rw_cells psegsAUS m2 (S + 156) [C4 (wz have)]),
    forall (CBUF : rw_cells psegsAUS m2 (SB + 36) [C1 c0; C1 c1; C1 c2; C1 c3]),
    forall (SVS : Z),
    forall (SZS : u8ro psegsAUS m2 SVS (repeat (Z_to_bv 8 0) 897)),
    forall (RMD : 16180 <= mode <= 16211),
    forall (RBT : 0 <= bits < 40),
    forall (RHD : 0 <= hold < 2 ^ bits),
    forall (RHV : 0 <= have < 2 ^ 32),
    forall (RS : rng RNG S 7176),
    forall (RSS : rng RNG SVS 897),
    forall (RSB : rng RNG (SB + 36) 4),
    forall (K : forall (mX : mem) (y5 y6 y7 y12 y13 y15 y16 y17 : word), munch [(SB + 36, SB + 40); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] m mX -> wmono psegsAUS m mX -> mem_inv psegsAUS mX -> (let '(md, hd, bt, hv) := drain_postA mode bits hold have in rw_cells psegsAUS mX (S + 8) [C4 (wz md)] /\ rw_cells psegsAUS mX (S + 96) [C8 (wz hd); C4 (wz bt)] /\ rw_cells psegsAUS mX (S + 156) [C4 (wz hv)] /\ 0 <= hv < 2 ^ 32) -> Q (MS (mkR x1 (wz SB) x3 x4 y5 y6 y7 x8 x9 x10 x11 y12 y13 x14 y15 y16 y17 x18 (wz (S + 8)) (wz S) (wz 2147450880) x22 (wz ((Z.shiftr (S + 8) 3) + 2147450880)) x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_inflateSync + 0x368))) fc None mX (seg_rom psegsAUS))),
    forall (SVSB : 2147450880 <= SVS /\ SVS + 897 <= 17594333495296),
    forall (HN897 : Z.of_nat (length (repeat (Z_to_bv 8 0) 897)) = 897),
    forall (ESVS : id (SVS = (Z.shiftr S 3) + 2147450880)),
    forall (MU : munch [(SB + 36, SB + 40); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] m m2),
    forall (WM : wmono psegsAUS m m2),
    forall (ESP1 : SVS + 1 = (Z.shiftr (S + 8) 3) + 2147450880),
    forall (RD : ov_read_bytes psegsAUS m (wa (SVS + 1)) 1 = Some [Z_to_bv 8 0]),
    forall (KS : mode <> 16211),
    forall (CMD : rw_cells psegsAUS m2 (S + 8) [C4 (wz 16211)]),
    forall (RD0 : ov_read_bytes psegsAUS m0 (wa (SVS + 13)) 1 = Some [Z_to_bv 8 0]),
    forall (RD1 : ov_read_bytes psegsAUS m0 (wa (SVS + 12)) 1 = Some [Z_to_bv 8 0]),
    forall (h : Z),
    forall (Eh : h = (Z.shiftr hold (bits mod 8))),
    forall (CHB : rw_cells psegsAUS m2 (S + 96) [C8 (wz h); C4 (wz (8 * 3))]),
    forall (EH8 : Z.shiftr (Z.land hold 18446744073709551615) (Z.land (Z.land bits 7) 63) = h),
    forall (HH : 0 <= h < 2 ^ 40),
    forall (KB0 : 7 < bits),
    forall (EN : bits / 8 = 3),
    evtF psegsAUS RNG Q (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some x31) TEmpty) (Some (wz (SVS + 13))) TEmpty) (Some (wz (8 * 3))) (TNode TEmpty (Some (wz (SVS + 1))) TEmpty)) (Some x3) (TNode (TNode TEmpty (Some (wz (S + 8))) TEmpty) (Some x11) (TNode TEmpty (Some x27) TEmpty))) (Some x1) (TNode (TNode (TNode TEmpty (Some (wz bits)) TEmpty) (Some x9) (TNode TEmpty (Some x25) TEmpty)) (Some (wz h)) (TNode (TNode TEmpty (Some (wz 2147450880)) TEmpty) (Some (wz (S + 96))) (TNode TEmpty (Some x29) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some (wz (SVS + 12))) TEmpty) (Some x8) (TNode TEmpty (Some x24) TEmpty)) (Some x4) (TNode (TNode TEmpty (Some (wz S)) TEmpty) (Some (wz (S + 104))) (TNode TEmpty (Some x28) TEmpty))) (Some (wz SB)) (TNode (TNode (TNode TEmpty (Some x18) TEmpty) (Some x10) (TNode TEmpty (Some x26) TEmpty)) (Some (wz 7)) (TNode (TNode TEmpty (Some x22) TEmpty) (Some x14) (TNode TEmpty (Some x30) TEmpty))))) FR (wz (addr! (AddrAUS.f_inflateSync + 0x1ec))) fc None m2 (seg_rom psegsAUS)).
  Proof.
    intros RNG FR fc Q m S SB mode bits hold have c0 c1 c2 c3 x1 x3 x4 x8 x9 x10 x11 x14 x18 x22 x24 x25 x26 x27 x28 x29 x30 x31 m0 m2 MI S16 SM S0 SB16 SBM SB0 APSB CHV CBUF SVS SZS RMD RBT RHD RHV RS RSS RSB K SVSB HN897 ESVS MU WM ESP1 RD KS CMD RD0 RD1 h Eh CHB EH8 HH KB0 EN.
      

      (sh_rd SZS 12; zstep; zstep; if_false; zstep; zstep; zstep).
      (sh_rd SZS 13; zstep; rewrite ?(sxb_small 0) by lia;
            zstep; rewrite ShadowKitA.le1_Z; mem_after_store; zstep; if_false; zstep; zstep; zstep; zstep; zstep).
      rend CHB EN.
      at_pc (addr! (AddrAUS.f_inflateSync + 0x220)). rmid SZS. rend CHB EN.
      at_pc (addr! (AddrAUS.f_inflateSync + 0x250)). rmid SZS. rend CHB EN.
       
      at_pc (addr! (AddrAUS.f_inflateSync + 0x2e8)). zstep.
      all: at_pc (addr! (AddrAUS.f_inflateSync + 0x2ec)).
      

      all: (zstep; zstep; zstep; sh_atx ESVS SVS S (S + 156) 19; sh_rd SZS 19; zstep; rewrite ?(sxb_small 0) by lia;
            zstep; if_false; zstep; zstep; zstep; zstep; zstep).
      all: at_pc (addr! (AddrAUS.f_inflateSync + 0x314)).
      all: bnormH CHB.
       
      all: lazymatch type of EN with _ = ?k => let n := eval vm_compute in (Z.to_nat k) in
             assert (ENN : Z.to_nat (bits / 8) = n) by (rewrite EN; reflexivity) end.
      all: lazymatch type of ENN with _ = ?n => set (bl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Zi.ZiSyncLemP.drain_bytes h n) end.
      all: lazymatch type of EN with _ = ?k => assert (BLN : ZIface.zlength bl = k)
             by (unfold bl; rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Zi.ZiSyncLemP.drain_bytes_len; reflexivity) end.
      all: lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
             assert (BB : bytes_at psegsAUS mm (SB + 36) (to_bytes bl))
               by (unfold bl, to_bytes; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Zi.ZiSyncLemP.drain_bytes map]; rewrite ?bvland8I;
                   rewrite ?Z.shiftr_shiftr by lia;
                   apply rw_cells_bytesI in CBUF; cbn [cells_bytes cbytes app] in CBUF;
                   eapply bytes_at_prefixI; exact CBUF) end.
      all: lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
             eapply (A_isyncLoopA.bsearch_loopA) with (m := mm) (B := SB + 36) (bl := bl) (j := 0) (g := 0) end.
      all: try bs_side BB BLN RSB.
       
      all: intros G N y6 y7 KG.
      all: (zstep; zstep; sh_atx ESVS SVS S (S + 156) 19; sh_rd SZS 19; zstep; rewrite ?(sxb_small 0) by lia; zstep;
            if_false; zstep; apply evtF_done).
      all: rewrite ESP1.
      all: eapply K; [exact MU| exact WM| exact MI| ].
      all: unfold drain_postA; rewrite (proj2 (Z.eqb_neq mode InflateState.SYNC)) by (unfold InflateState.SYNC; lia).
      all: assert (EG : fst (InflateSync.syncsearch 0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Zi.ZiSyncLemP.drain_bytes (Z.shiftr hold (bits mod 8))
                                                         (Z.to_nat (bits / 8)))) = G)
             by (rewrite ENN, <- Eh; unfold InflateSync.syncsearch; unfold bl in KG; cbn [skipn Z.to_nat] in KG;
                 rewrite KG; reflexivity).
      all: rewrite EG.
      all: lazymatch type of CHB with rw_cells _ _ _ [C8 (Z_to_bv 64 ?v); _] =>
             replace (Z.shiftr hold bits) with v
               by (rewrite Eh, ?Z.shiftr_shiftr by lia; f_equal; pose proof (Z.div_mod bits 8 ltac:(lia)); lia) end.
      all: pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Zi.ZiSyncLemP.ss_loop_range _ _ _ _ _ KG ltac:(lia)) as GR.
      all: (refine (conj CMD (conj CHB (conj CHV _))); lia).
  Qed.

  

  Lemma drain_n2A :
    forall (RNG : footprint),
    forall (FR : bvmap 5 word),
    forall (fc : bv 32),
    forall (Q : machine_state -> Prop),
    forall (m : mem),
    forall (S SB mode bits hold have : Z),
    forall (c0 c1 c2 c3 : byte),
    forall (x1 x3 x4 x8 x9 x10 x11 x14 x18 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    forall (m0 m2 : mem),
    forall (MI : mem_inv psegsAUS m2),
    forall (S16 : S mod 16 = 0),
    forall (SM : 0 <= S /\ S + 7176 <= 2147450880 \/ 17594333495296 <= S /\ S + 7176 <= 2 ^ 47),
    forall (S0 : 0 < S),
    forall (SB16 : SB mod 16 = 0),
    forall (SBM : 0 <= SB /\ SB + 40 <= 2147450880 \/ 17594333495296 <= SB /\ SB + 40 <= 2 ^ 47),
    forall (SB0 : 0 < SB),
    forall (APSB : S + 7176 <= SB \/ SB + 40 <= S),
    forall (CHV : rw_cells psegsAUS m2 (S + 156) [C4 (wz have)]),
    forall (CBUF : rw_cells psegsAUS m2 (SB + 36) [C1 c0; C1 c1; C1 c2; C1 c3]),
    forall (SVS : Z),
    forall (SZS : u8ro psegsAUS m2 SVS (repeat (Z_to_bv 8 0) 897)),
    forall (RMD : 16180 <= mode <= 16211),
    forall (RBT : 0 <= bits < 40),
    forall (RHD : 0 <= hold < 2 ^ bits),
    forall (RHV : 0 <= have < 2 ^ 32),
    forall (RS : rng RNG S 7176),
    forall (RSS : rng RNG SVS 897),
    forall (RSB : rng RNG (SB + 36) 4),
    forall (K : forall (mX : mem) (y5 y6 y7 y12 y13 y15 y16 y17 : word), munch [(SB + 36, SB + 40); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] m mX -> wmono psegsAUS m mX -> mem_inv psegsAUS mX -> (let '(md, hd, bt, hv) := drain_postA mode bits hold have in rw_cells psegsAUS mX (S + 8) [C4 (wz md)] /\ rw_cells psegsAUS mX (S + 96) [C8 (wz hd); C4 (wz bt)] /\ rw_cells psegsAUS mX (S + 156) [C4 (wz hv)] /\ 0 <= hv < 2 ^ 32) -> Q (MS (mkR x1 (wz SB) x3 x4 y5 y6 y7 x8 x9 x10 x11 y12 y13 x14 y15 y16 y17 x18 (wz (S + 8)) (wz S) (wz 2147450880) x22 (wz ((Z.shiftr (S + 8) 3) + 2147450880)) x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_inflateSync + 0x368))) fc None mX (seg_rom psegsAUS))),
    forall (SVSB : 2147450880 <= SVS /\ SVS + 897 <= 17594333495296),
    forall (HN897 : Z.of_nat (length (repeat (Z_to_bv 8 0) 897)) = 897),
    forall (ESVS : id (SVS = (Z.shiftr S 3) + 2147450880)),
    forall (MU : munch [(SB + 36, SB + 40); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] m m2),
    forall (WM : wmono psegsAUS m m2),
    forall (ESP1 : SVS + 1 = (Z.shiftr (S + 8) 3) + 2147450880),
    forall (RD : ov_read_bytes psegsAUS m (wa (SVS + 1)) 1 = Some [Z_to_bv 8 0]),
    forall (KS : mode <> 16211),
    forall (CMD : rw_cells psegsAUS m2 (S + 8) [C4 (wz 16211)]),
    forall (RD0 : ov_read_bytes psegsAUS m0 (wa (SVS + 13)) 1 = Some [Z_to_bv 8 0]),
    forall (RD1 : ov_read_bytes psegsAUS m0 (wa (SVS + 12)) 1 = Some [Z_to_bv 8 0]),
    forall (h : Z),
    forall (Eh : h = (Z.shiftr hold (bits mod 8))),
    forall (CHB : rw_cells psegsAUS m2 (S + 96) [C8 (wz h); C4 (wz (8 * 2))]),
    forall (EH8 : Z.shiftr (Z.land hold 18446744073709551615) (Z.land (Z.land bits 7) 63) = h),
    forall (HH : 0 <= h < 2 ^ 40),
    forall (KB0 : 7 < bits),
    forall (EN : bits / 8 = 2),
    evtF psegsAUS RNG Q (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some x31) TEmpty) (Some (wz (SVS + 13))) TEmpty) (Some (wz (8 * 2))) (TNode TEmpty (Some (wz (SVS + 1))) TEmpty)) (Some x3) (TNode (TNode TEmpty (Some (wz (S + 8))) TEmpty) (Some x11) (TNode TEmpty (Some x27) TEmpty))) (Some x1) (TNode (TNode (TNode TEmpty (Some (wz bits)) TEmpty) (Some x9) (TNode TEmpty (Some x25) TEmpty)) (Some (wz h)) (TNode (TNode TEmpty (Some (wz 2147450880)) TEmpty) (Some (wz (S + 96))) (TNode TEmpty (Some x29) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some (wz (SVS + 12))) TEmpty) (Some x8) (TNode TEmpty (Some x24) TEmpty)) (Some x4) (TNode (TNode TEmpty (Some (wz S)) TEmpty) (Some (wz (S + 104))) (TNode TEmpty (Some x28) TEmpty))) (Some (wz SB)) (TNode (TNode (TNode TEmpty (Some x18) TEmpty) (Some x10) (TNode TEmpty (Some x26) TEmpty)) (Some (wz 7)) (TNode (TNode TEmpty (Some x22) TEmpty) (Some x14) (TNode TEmpty (Some x30) TEmpty))))) FR (wz (addr! (AddrAUS.f_inflateSync + 0x1ec))) fc None m2 (seg_rom psegsAUS)).
  Proof.
    intros RNG FR fc Q m S SB mode bits hold have c0 c1 c2 c3 x1 x3 x4 x8 x9 x10 x11 x14 x18 x22 x24 x25 x26 x27 x28 x29 x30 x31 m0 m2 MI S16 SM S0 SB16 SBM SB0 APSB CHV CBUF SVS SZS RMD RBT RHD RHV RS RSS RSB K SVSB HN897 ESVS MU WM ESP1 RD KS CMD RD0 RD1 h Eh CHB EH8 HH KB0 EN.
      

      (sh_rd SZS 12; zstep; zstep; if_false; zstep; zstep; zstep).
      (sh_rd SZS 13; zstep; rewrite ?(sxb_small 0) by lia;
            zstep; rewrite ShadowKitA.le1_Z; mem_after_store; zstep; if_false; zstep; zstep; zstep; zstep; zstep).
      rend CHB EN.
      at_pc (addr! (AddrAUS.f_inflateSync + 0x220)). rmid SZS. rend CHB EN.
       
      at_pc (addr! (AddrAUS.f_inflateSync + 0x2e0)). zstep. zstep.
      all: at_pc (addr! (AddrAUS.f_inflateSync + 0x2ec)).
      

      all: (zstep; zstep; zstep; sh_atx ESVS SVS S (S + 156) 19; sh_rd SZS 19; zstep; rewrite ?(sxb_small 0) by lia;
            zstep; if_false; zstep; zstep; zstep; zstep; zstep).
      all: at_pc (addr! (AddrAUS.f_inflateSync + 0x314)).
      all: bnormH CHB.
       
      all: lazymatch type of EN with _ = ?k => let n := eval vm_compute in (Z.to_nat k) in
             assert (ENN : Z.to_nat (bits / 8) = n) by (rewrite EN; reflexivity) end.
      all: lazymatch type of ENN with _ = ?n => set (bl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Zi.ZiSyncLemP.drain_bytes h n) end.
      all: lazymatch type of EN with _ = ?k => assert (BLN : ZIface.zlength bl = k)
             by (unfold bl; rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Zi.ZiSyncLemP.drain_bytes_len; reflexivity) end.
      all: lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
             assert (BB : bytes_at psegsAUS mm (SB + 36) (to_bytes bl))
               by (unfold bl, to_bytes; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Zi.ZiSyncLemP.drain_bytes map]; rewrite ?bvland8I;
                   rewrite ?Z.shiftr_shiftr by lia;
                   apply rw_cells_bytesI in CBUF; cbn [cells_bytes cbytes app] in CBUF;
                   eapply bytes_at_prefixI; exact CBUF) end.
      all: lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
             eapply (A_isyncLoopA.bsearch_loopA) with (m := mm) (B := SB + 36) (bl := bl) (j := 0) (g := 0) end.
      all: try bs_side BB BLN RSB.
       
      all: intros G N y6 y7 KG.
      all: (zstep; zstep; sh_atx ESVS SVS S (S + 156) 19; sh_rd SZS 19; zstep; rewrite ?(sxb_small 0) by lia; zstep;
            if_false; zstep; apply evtF_done).
      all: rewrite ESP1.
      all: eapply K; [exact MU| exact WM| exact MI| ].
      all: unfold drain_postA; rewrite (proj2 (Z.eqb_neq mode InflateState.SYNC)) by (unfold InflateState.SYNC; lia).
      all: assert (EG : fst (InflateSync.syncsearch 0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Zi.ZiSyncLemP.drain_bytes (Z.shiftr hold (bits mod 8))
                                                         (Z.to_nat (bits / 8)))) = G)
             by (rewrite ENN, <- Eh; unfold InflateSync.syncsearch; unfold bl in KG; cbn [skipn Z.to_nat] in KG;
                 rewrite KG; reflexivity).
      all: rewrite EG.
      all: lazymatch type of CHB with rw_cells _ _ _ [C8 (Z_to_bv 64 ?v); _] =>
             replace (Z.shiftr hold bits) with v
               by (rewrite Eh, ?Z.shiftr_shiftr by lia; f_equal; pose proof (Z.div_mod bits 8 ltac:(lia)); lia) end.
      all: pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Zi.ZiSyncLemP.ss_loop_range _ _ _ _ _ KG ltac:(lia)) as GR.
      all: (refine (conj CMD (conj CHB (conj CHV _))); lia).
  Qed.

  

  Lemma drain_n1A :
    forall (RNG : footprint),
    forall (FR : bvmap 5 word),
    forall (fc : bv 32),
    forall (Q : machine_state -> Prop),
    forall (m : mem),
    forall (S SB mode bits hold have : Z),
    forall (c0 c1 c2 c3 : byte),
    forall (x1 x3 x4 x8 x9 x10 x11 x14 x18 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    forall (m0 m2 : mem),
    forall (MI : mem_inv psegsAUS m2),
    forall (S16 : S mod 16 = 0),
    forall (SM : 0 <= S /\ S + 7176 <= 2147450880 \/ 17594333495296 <= S /\ S + 7176 <= 2 ^ 47),
    forall (S0 : 0 < S),
    forall (SB16 : SB mod 16 = 0),
    forall (SBM : 0 <= SB /\ SB + 40 <= 2147450880 \/ 17594333495296 <= SB /\ SB + 40 <= 2 ^ 47),
    forall (SB0 : 0 < SB),
    forall (APSB : S + 7176 <= SB \/ SB + 40 <= S),
    forall (CHV : rw_cells psegsAUS m2 (S + 156) [C4 (wz have)]),
    forall (CBUF : rw_cells psegsAUS m2 (SB + 36) [C1 c0; C1 c1; C1 c2; C1 c3]),
    forall (SVS : Z),
    forall (SZS : u8ro psegsAUS m2 SVS (repeat (Z_to_bv 8 0) 897)),
    forall (RMD : 16180 <= mode <= 16211),
    forall (RBT : 0 <= bits < 40),
    forall (RHD : 0 <= hold < 2 ^ bits),
    forall (RHV : 0 <= have < 2 ^ 32),
    forall (RS : rng RNG S 7176),
    forall (RSS : rng RNG SVS 897),
    forall (RSB : rng RNG (SB + 36) 4),
    forall (K : forall (mX : mem) (y5 y6 y7 y12 y13 y15 y16 y17 : word), munch [(SB + 36, SB + 40); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] m mX -> wmono psegsAUS m mX -> mem_inv psegsAUS mX -> (let '(md, hd, bt, hv) := drain_postA mode bits hold have in rw_cells psegsAUS mX (S + 8) [C4 (wz md)] /\ rw_cells psegsAUS mX (S + 96) [C8 (wz hd); C4 (wz bt)] /\ rw_cells psegsAUS mX (S + 156) [C4 (wz hv)] /\ 0 <= hv < 2 ^ 32) -> Q (MS (mkR x1 (wz SB) x3 x4 y5 y6 y7 x8 x9 x10 x11 y12 y13 x14 y15 y16 y17 x18 (wz (S + 8)) (wz S) (wz 2147450880) x22 (wz ((Z.shiftr (S + 8) 3) + 2147450880)) x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_inflateSync + 0x368))) fc None mX (seg_rom psegsAUS))),
    forall (SVSB : 2147450880 <= SVS /\ SVS + 897 <= 17594333495296),
    forall (HN897 : Z.of_nat (length (repeat (Z_to_bv 8 0) 897)) = 897),
    forall (ESVS : id (SVS = (Z.shiftr S 3) + 2147450880)),
    forall (MU : munch [(SB + 36, SB + 40); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] m m2),
    forall (WM : wmono psegsAUS m m2),
    forall (ESP1 : SVS + 1 = (Z.shiftr (S + 8) 3) + 2147450880),
    forall (RD : ov_read_bytes psegsAUS m (wa (SVS + 1)) 1 = Some [Z_to_bv 8 0]),
    forall (KS : mode <> 16211),
    forall (CMD : rw_cells psegsAUS m2 (S + 8) [C4 (wz 16211)]),
    forall (RD0 : ov_read_bytes psegsAUS m0 (wa (SVS + 13)) 1 = Some [Z_to_bv 8 0]),
    forall (RD1 : ov_read_bytes psegsAUS m0 (wa (SVS + 12)) 1 = Some [Z_to_bv 8 0]),
    forall (h : Z),
    forall (Eh : h = (Z.shiftr hold (bits mod 8))),
    forall (CHB : rw_cells psegsAUS m2 (S + 96) [C8 (wz h); C4 (wz (8 * 1))]),
    forall (EH8 : Z.shiftr (Z.land hold 18446744073709551615) (Z.land (Z.land bits 7) 63) = h),
    forall (HH : 0 <= h < 2 ^ 40),
    forall (KB0 : 7 < bits),
    forall (EN : bits / 8 = 1),
    evtF psegsAUS RNG Q (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some x31) TEmpty) (Some (wz (SVS + 13))) TEmpty) (Some (wz (8 * 1))) (TNode TEmpty (Some (wz (SVS + 1))) TEmpty)) (Some x3) (TNode (TNode TEmpty (Some (wz (S + 8))) TEmpty) (Some x11) (TNode TEmpty (Some x27) TEmpty))) (Some x1) (TNode (TNode (TNode TEmpty (Some (wz bits)) TEmpty) (Some x9) (TNode TEmpty (Some x25) TEmpty)) (Some (wz h)) (TNode (TNode TEmpty (Some (wz 2147450880)) TEmpty) (Some (wz (S + 96))) (TNode TEmpty (Some x29) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some (wz (SVS + 12))) TEmpty) (Some x8) (TNode TEmpty (Some x24) TEmpty)) (Some x4) (TNode (TNode TEmpty (Some (wz S)) TEmpty) (Some (wz (S + 104))) (TNode TEmpty (Some x28) TEmpty))) (Some (wz SB)) (TNode (TNode (TNode TEmpty (Some x18) TEmpty) (Some x10) (TNode TEmpty (Some x26) TEmpty)) (Some (wz 7)) (TNode (TNode TEmpty (Some x22) TEmpty) (Some x14) (TNode TEmpty (Some x30) TEmpty))))) FR (wz (addr! (AddrAUS.f_inflateSync + 0x1ec))) fc None m2 (seg_rom psegsAUS)).
  Proof.
    intros RNG FR fc Q m S SB mode bits hold have c0 c1 c2 c3 x1 x3 x4 x8 x9 x10 x11 x14 x18 x22 x24 x25 x26 x27 x28 x29 x30 x31 m0 m2 MI S16 SM S0 SB16 SBM SB0 APSB CHV CBUF SVS SZS RMD RBT RHD RHV RS RSS RSB K SVSB HN897 ESVS MU WM ESP1 RD KS CMD RD0 RD1 h Eh CHB EH8 HH KB0 EN.
      

      (sh_rd SZS 12; zstep; zstep; if_false; zstep; zstep; zstep).
      (sh_rd SZS 13; zstep; rewrite ?(sxb_small 0) by lia;
            zstep; rewrite ShadowKitA.le1_Z; mem_after_store; zstep; if_false; zstep; zstep; zstep; zstep; zstep).
      rend CHB EN.
       
      at_pc (addr! (AddrAUS.f_inflateSync + 0x2d8)). zstep. zstep.
      all: at_pc (addr! (AddrAUS.f_inflateSync + 0x2ec)).
      

      all: (zstep; zstep; zstep; sh_atx ESVS SVS S (S + 156) 19; sh_rd SZS 19; zstep; rewrite ?(sxb_small 0) by lia;
            zstep; if_false; zstep; zstep; zstep; zstep; zstep).
      all: at_pc (addr! (AddrAUS.f_inflateSync + 0x314)).
      all: bnormH CHB.
       
      all: lazymatch type of EN with _ = ?k => let n := eval vm_compute in (Z.to_nat k) in
             assert (ENN : Z.to_nat (bits / 8) = n) by (rewrite EN; reflexivity) end.
      all: lazymatch type of ENN with _ = ?n => set (bl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Zi.ZiSyncLemP.drain_bytes h n) end.
      all: lazymatch type of EN with _ = ?k => assert (BLN : ZIface.zlength bl = k)
             by (unfold bl; rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Zi.ZiSyncLemP.drain_bytes_len; reflexivity) end.
      all: lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
             assert (BB : bytes_at psegsAUS mm (SB + 36) (to_bytes bl))
               by (unfold bl, to_bytes; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Zi.ZiSyncLemP.drain_bytes map]; rewrite ?bvland8I;
                   rewrite ?Z.shiftr_shiftr by lia;
                   apply rw_cells_bytesI in CBUF; cbn [cells_bytes cbytes app] in CBUF;
                   eapply bytes_at_prefixI; exact CBUF) end.
      all: lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
             eapply (A_isyncLoopA.bsearch_loopA) with (m := mm) (B := SB + 36) (bl := bl) (j := 0) (g := 0) end.
      all: try bs_side BB BLN RSB.
       
      all: intros G N y6 y7 KG.
      all: (zstep; zstep; sh_atx ESVS SVS S (S + 156) 19; sh_rd SZS 19; zstep; rewrite ?(sxb_small 0) by lia; zstep;
            if_false; zstep; apply evtF_done).
      all: rewrite ESP1.
      all: eapply K; [exact MU| exact WM| exact MI| ].
      all: unfold drain_postA; rewrite (proj2 (Z.eqb_neq mode InflateState.SYNC)) by (unfold InflateState.SYNC; lia).
      all: assert (EG : fst (InflateSync.syncsearch 0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Zi.ZiSyncLemP.drain_bytes (Z.shiftr hold (bits mod 8))
                                                         (Z.to_nat (bits / 8)))) = G)
             by (rewrite ENN, <- Eh; unfold InflateSync.syncsearch; unfold bl in KG; cbn [skipn Z.to_nat] in KG;
                 rewrite KG; reflexivity).
      all: rewrite EG.
      all: lazymatch type of CHB with rw_cells _ _ _ [C8 (Z_to_bv 64 ?v); _] =>
             replace (Z.shiftr hold bits) with v
               by (rewrite Eh, ?Z.shiftr_shiftr by lia; f_equal; pose proof (Z.div_mod bits 8 ltac:(lia)); lia) end.
      all: pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Zi.ZiSyncLemP.ss_loop_range _ _ _ _ _ KG ltac:(lia)) as GR.
      all: (refine (conj CMD (conj CHB (conj CHV _))); lia).
  Qed.

  Lemma isync_drainA_ok : isync_drainA.
  Proof.
    unfold isync_drainA.
    intros RNG FR fc Q m S SB mode bits hold have c0 c1 c2 c3
      x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
      MI S16 SM S0 SB16 SBM SB0 APSB CMD CHB CHV CBUF SZS RMD RBT RHD RHV RS RSS RSB K.
    cbv beta.
    unfold amem_rng, HIGHMEM_LO, SHB in SM, SBM.
    unfold shz0 in SZS. rewrite (nshz_alI S 7176) in SZS by (Z.div_mod_to_equations; lia).
    change (Z.to_nat (7176 / 8)) with 897%nat in SZS.
    unfold shadow_of, SHB in SZS, RSS.
    assert (SVSB : 2147450880 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 897 <= 17594333495296)
      by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
    assert (HN897 : Z.of_nat (length (repeat (Z_to_bv 8 0) 897)) = 897) by (rewrite repeat_length; reflexivity).
    set (SVS := Z.shiftr S 3 + 2147450880) in *.
    assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
    pose proof (munch_refl [(SB + 36, SB + 40); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] m) as MU.
    pose proof (wmono_refl psegsAUS m) as WM.
     
    assert (ESP1 : SVS + 1 = Z.shiftr (S + 8) 3 + 2147450880)
      by (symmetry; apply (shb_off S); [Z.div_mod_to_equations;lia| lia| unfold id in ESVS; exact ESVS| lia| lia]).
     
    zstep. zstep. zstep. sh_atx ESVS SVS S (S + 8) 1.
    sh_rd SZS 1. zstep. rewrite ?(sxb_small 0) by lia. zstep. if_false.
     
    zstep. rewrite (Stdio_pure.sx32_small mode) by lia. zstep. zstep. zstep.
    if_cases KS; zify_cond KS.
    {  
      apply evtF_done. rewrite ESP1. eapply K; [exact MU| exact WM| exact MI| ].
      unfold drain_postA. rewrite (proj2 (Z.eqb_eq mode InflateState.SYNC)) by (unfold InflateState.SYNC; lia).
      exact (conj CMD (conj CHB (conj CHV RHV))). }
     
    zstep. rewrite ?(sxb_small 0) by lia. zstep. if_false.
    

    zstep. zstep. zstep. zstep. zstep. zstep. zstep. sh_atx ESVS SVS S (S + 104) 13.
    sh_rd SZS 13. zstep. rewrite ?(sxb_small 0) by lia. zstep. if_false.
     
    zstep. zstep. zstep. sh_atx ESVS SVS S (S + 96) 12. sh_rd SZS 12. zstep. zstep. if_false.
    

    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    rewrite ?(zx32_litI bits) by lia. rewrite ?(unsigned_lit bits) by lia. rewrite ?(land_m8I bits) by lia.
    rewrite ?(zx32_litI bits) in CHB by lia. rewrite ?(unsigned_lit bits) in CHB by lia.
    rewrite ?(land_m8I bits) in CHB by lia.
    unfold bv_ltu. rewrite ?unsigned_lit by lia.
     
    assert (EH8 : Z.shiftr (Z.land hold 18446744073709551615) (Z.land (Z.land bits 7) 63) = Z.shiftr hold (bits mod 8)).
    { change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
      assert (HB : hold < 2 ^ 64) by (apply (Z.lt_le_trans _ (2 ^ bits)); [lia| apply Z.pow_le_mono_r; lia]).
      rewrite (Z.mod_small hold) by lia.
      change 7 with (Z.ones 3). change 63 with (Z.ones 6). rewrite !Z.land_ones by lia.
      rewrite (Z.mod_small (bits mod 2 ^ 3)) by (pose proof (Z.mod_pos_bound bits (2 ^ 3)); lia). reflexivity. }
    rewrite EH8 in CHB. rewrite EH8.
    remember (Z.shiftr hold (bits mod 8)) as h eqn:Eh.
    assert (HH : 0 <= h < 2 ^ 40).
    { rewrite Eh. pose proof (Z.mod_pos_bound bits 8 ltac:(lia)) as BM.
      assert (HB40 : hold < 2 ^ 40) by (apply (Z.lt_le_trans _ (2 ^ bits)); [lia| apply Z.pow_le_mono_r; lia]).
      rewrite Z.shiftr_div_pow2 by lia.
      pose proof (Z.pow_pos_nonneg 2 (bits mod 8) ltac:(lia) ltac:(lia)) as PP.
      split; [apply Z.div_pos; lia|].
      apply (Z.le_lt_trans _ hold); [apply Z.div_le_upper_bound; nia| lia]. }
    if_cases KB0; zify_cond KB0.
    { 

      zstep. zstep. zstep. sh_atx ESVS SVS S (S + 156) 19. sh_rd SZS 19. zstep. rewrite ?(sxb_small 0) by lia.
      zstep. if_false. zstep. zstep. zstep.
       
      zstep. zstep. sh_atx ESVS SVS S (S + 156) 19. sh_rd SZS 19. zstep. rewrite ?(sxb_small 0) by lia. zstep.
      if_false. zstep.
      apply evtF_done. rewrite ESP1. eapply K; [exact MU| exact WM| exact MI| ].
      unfold drain_postA. rewrite (proj2 (Z.eqb_neq mode InflateState.SYNC)) by (unfold InflateState.SYNC; lia).
      replace (Z.to_nat (bits / 8)) with 0%nat by (rewrite Z.div_small by lia; reflexivity).
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Zi.ZiSyncLemP.drain_bytes InflateSync.syncsearch InflateSync.syncsearch_loop fst].
      replace (Z.shiftr hold bits) with h by (rewrite Eh, (Z.mod_small bits 8) by lia; reflexivity).
      replace (8 * (bits / 8)) with 0 in CHB by (rewrite Z.div_small by lia; lia).
      refine (conj CMD (conj CHB (conj CHV _))). lia. }
    assert (NN : bits / 8 = 1 \/ bits / 8 = 2 \/ bits / 8 = 3 \/ bits / 8 = 4)
      by (clear - KB0 RBT; Z.div_mod_to_equations; lia).
    destruct NN as [EN|[EN|[EN|EN]]]; rewrite EN in CHB; rewrite ?EN.
    -  
      exact (drain_n1A RNG FR fc Q m S SB mode bits hold have c0 c1 c2 c3 x1 x3 x4 x8 x9 x10 x11 x14 x18 x22 x24 x25 x26 x27 x28 x29 x30 x31 m0 m2 MI S16 SM S0 SB16 SBM SB0 APSB CHV CBUF SVS SZS RMD RBT RHD RHV RS RSS RSB K SVSB HN897 ESVS MU WM ESP1 RD KS CMD RD0 RD1 h Eh CHB EH8 HH KB0 EN).
    -  
      exact (drain_n2A RNG FR fc Q m S SB mode bits hold have c0 c1 c2 c3 x1 x3 x4 x8 x9 x10 x11 x14 x18 x22 x24 x25 x26 x27 x28 x29 x30 x31 m0 m2 MI S16 SM S0 SB16 SBM SB0 APSB CHV CBUF SVS SZS RMD RBT RHD RHV RS RSS RSB K SVSB HN897 ESVS MU WM ESP1 RD KS CMD RD0 RD1 h Eh CHB EH8 HH KB0 EN).
    -  
      exact (drain_n3A RNG FR fc Q m S SB mode bits hold have c0 c1 c2 c3 x1 x3 x4 x8 x9 x10 x11 x14 x18 x22 x24 x25 x26 x27 x28 x29 x30 x31 m0 m2 MI S16 SM S0 SB16 SBM SB0 APSB CHV CBUF SVS SZS RMD RBT RHD RHV RS RSS RSB K SVSB HN897 ESVS MU WM ESP1 RD KS CMD RD0 RD1 h Eh CHB EH8 HH KB0 EN).
    -  
      exact (drain_n4A RNG FR fc Q m S SB mode bits hold have c0 c1 c2 c3 x1 x3 x4 x8 x9 x10 x11 x14 x18 x22 x24 x25 x26 x27 x28 x29 x30 x31 m0 m2 MI S16 SM S0 SB16 SBM SB0 APSB CHV CBUF SVS SZS RMD RBT RHD RHV RS RSS RSB K SVSB HN897 ESVS MU WM ESP1 RD KS CMD RD0 RD1 h Eh CHB EH8 HH KB0 EN).
  Qed.
End DrainA.
