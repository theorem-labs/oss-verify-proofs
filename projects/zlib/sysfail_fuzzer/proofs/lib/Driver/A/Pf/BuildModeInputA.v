(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Walk Tac Image Arr Cells Frame Mem Step ZBridge RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require BuildModeInputStateA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ASegKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation segs := psegsAS.

Inductive site := Base | Count | Suffix.
Definition start s := match s with Base=>0x5c | Count=>0xc8 | Suffix=>0x188 end.
Definition finish s := match s with Base=>0xbc | Count=>0x13c | Suffix=>0x1f4 end.
Definition modulus s := match s with Base=>5 | Count=>7 | Suffix=>21 end.
Section Input.
  Context {rc:runConstT}.
  Variables (R:footprint) (Q:machine_state->Prop) (F:bvmap 5 word) (fc:bv 32).
  Variables x1 x2 x3 x4 x7 x8 x9 x11 x12 x15 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word.
  Variable a:Z.
  Definition regs (s:site) (source state7 other tmp:word) :=
    let suffix:=match s with Suffix=>true|_=>false end in
    mkR x1 x2 x3 x4 (wz (shadow_of (a+16))) (wz (shadow_of (a+32))) state7 x8 x9 (wz (a+16)) x11 x12
      (wz a) (wz (a+32)) (if suffix then x15 else source) (if suffix then source else wz (Z.shiftr a 3)) (wz SHB)
      (if suffix then other else x18) (if suffix then tmp else x19) x20 x21 x22 x23 x24 x25 x26 x27
      (if suffix then x28 else other) (if suffix then wz (shadow_of a) else tmp)
      (if suffix then wz 135 else x30) (if suffix then wz 21 else x31).
  Definition result s fe val u t :=
    match s with
    | Base => regs Base u (wz val) (wz fe) t
    | Count => regs Count u x7 (wz val) t
    | Suffix => regs Suffix (wz val) x7 u t
    end.
  #[local] Abbreviation ev m p r := (evtF segs R Q (MS r F (wz (AddrAS.f_build_mode+p)) fc None m (seg_rom segs))).
  #[local] Abbreviation image_range := (rng R AddrAS.img_lo (AddrAS.img_hi-AddrAS.img_lo)).

  Lemma entry m v (x5 x6 x13 x14 x16 x17:word) :
    shbase_ok segs m -> image_range -> VAT segs m a v -> rng R a VSIZE ->
    rng R (shadow_of (a+16)) 1 -> rng R (shadow_of (a+32)) 1 ->
    ov_read_bytes segs m (wa (shadow_of (a+16))) 1=Some [Z_to_bv 8 0] ->
    ov_read_bytes segs m (wa (shadow_of (a+32))) 1=Some [Z_to_bv 8 0] ->
    ev m (start Base) (regs Base (wz (mv_pc v)) x7 (wz (mv_frame_end v)) x29) ->
    ev m 0x18 (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz a) x11 x12 x13 x14 x15 x16 x17
      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31).
  Proof.
    intros (got & global) image vm area s16 s32 c16 c32 K. vat_open vm.
    pose proof area as (low & high & _). unfold regs,shadow_of,A_SHGOT,A_SHVAR,VSIZE in *.
    do 6 zstep. rewrite ?Z.mod_small by lia. do 3 zstep. if_false.
    do 2 zstep. rewrite ?Z.mod_small by lia. do 3 zstep. if_false.
    do 3 zstep. rewrite ?Z.mod_small by lia. exact K.
  Qed.

  Lemma count_entry m v source tmp :
    image_range -> VAT segs m a v -> rng R a VSIZE -> rng R (shadow_of (a+16)) 1 ->
    ov_read_bytes segs m (wa (shadow_of (a+16))) 1=Some [Z_to_bv 8 0] ->
    ev m (start Count) (regs Count (wz (mv_pc v)) x7 (wz (mv_frame_end v)) tmp) ->
    ev m (finish Base) (regs Count source x7 (wz (mv_frame_end v)) tmp).
  Proof.
    intros image vm area shade check K. vat_open vm. unfold regs,shadow_of,VSIZE in *.
    do 2 zstep. if_false. zstep. exact K.
  Qed.

  Lemma suffix_entry m v source old tmp :
    image_range -> VAT segs m a v -> rng R a VSIZE ->
    rng R (shadow_of (a+16)) 1 -> rng R (shadow_of (a+32)) 1 ->
    ov_read_bytes segs m (wa (shadow_of (a+16))) 1=Some [Z_to_bv 8 0] ->
    ov_read_bytes segs m (wa (shadow_of (a+32))) 1=Some [Z_to_bv 8 0] ->
    ev m (start Suffix) (regs Suffix (wz (mv_pc v)) x7 (wz (mv_frame_end v)) tmp) ->
    ev m 0x170 (regs Suffix source x7 old tmp).
  Proof.
    intros image vm area s16 s32 c16 c32 K. vat_open vm. unfold regs,shadow_of,VSIZE in *.
    do 2 zstep. if_false. do 2 zstep. if_false. do 2 zstep. exact K.
  Qed.

  Lemma exhausted m s pc fe tmp :
    0<=fe<=pc -> pc<2^47 -> image_range ->
    (forall u t,ev m (finish s) (result s fe 0 u t)) ->
    ev m (start s) (regs s (wz pc) x7 (wz fe) tmp).
  Proof.
    intros bounds cap image K. destruct s;cbn [finish start result] in *;unfold regs in *;
      zstep;brF_t eof;zstep;apply K.
  Qed.

  Lemma live m s v b k tmp :
    let pc:=mv_pc v in let fe:=mv_frame_end v in let prog:=mv_prog v in let ptr:=prog+pc in
    let next:=BuildModeInputStateA.advanced m a v in
    0<=pc<fe -> fe<2^47 -> 0<=ptr<2^47 -> 0<=a -> 0<=bv_unsigned b<256 ->
    rng R a 648 -> rng R (shadow_of a) 1 -> rng R (shadow_of (a+16)) 1 -> rng R ptr 1 ->
    rng R (shadow_of ptr) 1 -> image_range ->
    ov_read_bytes segs m (wa (shadow_of a)) 1=Some [Z_to_bv 8 0] ->
    ov_read_bytes segs m (wa (shadow_of (a+16))) 1=Some [Z_to_bv 8 0] ->
    ov_read_bytes segs m (wa a) 8=Some (le8 (wz prog)) -> store_ok segs m (wa (a+16)) 8=true ->
    ov_read_bytes segs next (wa (shadow_of ptr)) 1=Some [Z_to_bv 8 k] -> addr_ok ptr k ->
    ov_read_bytes segs next (wa ptr) 1=Some [b] ->
    (forall u t,ev next (finish s) (result s fe (bv_unsigned b mod modulus s) u t)) ->
    ev m (start s) (regs s (wz pc) x7 (wz fe) tmp).
  Proof.
    intros pc fe prog ptr next input cap address va byte vm shadow shadow16 data shade image check check16 buffer writable region valid contents K.
    unfold ptr in *. unfold next,BuildModeInputStateA.advanced,pc in region,contents,K,writable.
    fold pc in region,contents,K. unfold shadow_of in *.
    destruct s;cbn [start finish modulus result] in *;unfold regs,shadow_of in *;zstep;brF_f more.
    1-2: zstep.
    all: zstep. all: zstep. all: if_false. all: zstep. all: zstep. all: if_false.
    all: do 3 zstep;unfold wa in region,contents,K;
      remember (write_to_mem m (wz (a+16)) (le8 (wz (pc+1)))) as mm eqn:E in *;clear E.
    all: do 4 zstep.
    all: destruct valid as [->|(small & allowed)].
    all: first [rewrite ASegKitA.sxb_small by lia;zstep;brF_t partial;do 2 zstep;rewrite ASegKitA.lts_land7 by lia
               |zstep;if_false].
    all: zstep.
    1-2: do 8 zstep.
    3-4: do 13 zstep.
    5-6: do 12 zstep.
    all: match goal with |- context [wz (Z.land ?e 255)] =>
      let k:=lazymatch type of K with context [bv_unsigned ?operand mod ?divisor] => divisor end in
      let f:=eval pattern (bv_unsigned b) in (Z.land e 255 =? bv_unsigned b mod k) in
      lazymatch f with ?p _ => pose proof (byte_cases p ltac:(vm_compute;reflexivity) _ byte) as B end;
      cbv beta in B;apply Z.eqb_eq in B;rewrite B;apply K end.
  Qed.

  Lemma read m s v payload tmp :
    u8_pre a v payload -> amem_rng a VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) -> 0<mv_prog_len v ->
    VAT segs m a v -> mem_inv segs m -> u8ro segs m (mv_prog v) payload ->
    shz0 segs m a VSIZE -> shz segs m (mv_prog v) (mv_prog_len v) ->
    rng R a VSIZE -> rng R (shadow_of a) (Z.of_nat (nshz a VSIZE)) ->
    rng R (mv_prog v) (mv_prog_len v) -> rng R (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    image_range ->
    (forall m' u t, VAT segs m' a (set_pc v (u8_pc v)) -> mem_inv segs m' -> u8ro segs m' (mv_prog v) payload ->
      shz0 segs m' a VSIZE -> shz segs m' (mv_prog v) (mv_prog_len v) ->
      munch [(a+16,a+24)] m m' -> wmono segs m m' ->
      ev m' (finish s) (result s (mv_frame_end v) (u8_val v payload mod modulus s) u t)) ->
    ev m (start s) (regs s (wz (mv_pc v)) x7 (wz (mv_frame_end v)) tmp).
  Proof.
    intros pre ordinary program size vm inv bytes clearv protected vr vsh pr psh image K.
    pose proof pre as (wf & aligned & va & top & len & bound & limit & pb & sep).
    pose proof (wf_pc v wf) as pc. unfold zu64 in pc.
    assert (prog_limit:mv_prog v+mv_prog_len v<=2^47) by (unfold amem_rng,SHB,HIGHMEM_LO in program;lia).
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [more|eof].
    - destruct (BuildModeInputStateA.advance m a v ltac:(lia) ltac:(unfold VSIZE in top;lia) inv vm)
        as (ok & advanced_vm & writes & mono & memory).
      destruct (BuildModeInputStateA.preserve m _ a v payload pre ordinary program size writes bytes clearv protected)
        as (bytes' & clearv' & protected').
      destruct (BuildModeInputStateA.operand R _ v payload ltac:(lia) limit ltac:(lia) prog_limit len bytes' protected' pr psh)
        as (source & src_shadow & b & k & value & byte & input & test & valid).
      destruct (BuildModeInputStateA.vm_shadow R m a 0 aligned ltac:(lia) ltac:(lia) clearv vsh) as (s0 & c0).
      destruct (BuildModeInputStateA.vm_shadow R m a 2 aligned ltac:(lia) ltac:(lia) clearv vsh) as (s16 & c16).
      replace (a+8*0) with a in s0,c0 by lia. change (8*2) with 16 in s16,c16.
      pose proof (rw_cells_read_at segs m a (vcells v) 0 _ 8 (wa a) vm eq_refl eq_refl ltac:(f_equal;lia)) as buffer.
      eapply (live m s v b k tmp);try eassumption;try lia.
      intros u t. rewrite value in K. unfold u8_pc in K. rewrite (proj2 (Z.ltb_lt _ _) more) in K.
      apply K;assumption.
    - eapply exhausted;[lia|lia|exact image|]. intros u t.
      unfold u8_val,u8_pc in K. rewrite (proj2 (Z.ltb_ge _ _) eof) in K.
      replace (set_pc v (mv_pc v)) with v in K by (destruct v;reflexivity).
      replace (0 mod modulus s) with 0 in K by (destruct s;reflexivity).
      apply K;try assumption;[apply munch_refl|apply wmono_refl].
  Qed.
End Input.
