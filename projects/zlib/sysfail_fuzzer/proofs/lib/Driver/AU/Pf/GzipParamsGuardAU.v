(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require G_gzrep_fields.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation segs := psegsAUS.

Definition access (R : footprint) (m : word -> option byte) p ofs (c:cell) :=
  rng R (p+ofs) (Z.of_nat (csize c)) /\ rng R (shadow_of (p+ofs)) 1 /\
  ov_read_bytes segs m (wa (shadow_of (p+ofs))) 1 = Some [Z_to_bv 8 0] /\
  rw_cells segs m (p+ofs) [c].

Definition field R m p ofs v := gz_s32 v /\ access R m p ofs (C4 (wz v)).

Lemma access_at R m p ofs c :
  gz_blkA m p -> gz_fpA R p -> 0<=ofs<248 -> ofs+Z.of_nat (csize c)<=248 ->
  rw_cells segs m (p+ofs) [c] -> access R m p ofs c.
Proof.
  intros (aligned & clean & addr) (data & shade) off cap cell.
  assert (positive:0<=p) by (unfold amem_rng,HIGHMEM_LO in addr;lia).
  pose proof (nshz_248 p positive aligned) as count.
  unfold shz0 in clean. rewrite count in clean,shade. change (Z.of_nat 31) with 31 in shade.
  assert (loc : shadow_of (p+ofs) = shadow_of p + ofs/8).
  { unfold shadow_of. rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8.
    Z.div_mod_to_equations;lia. }
  assert (index:0<=ofs/8<31) by (Z.div_mod_to_equations;lia).
  split;[eapply rng_sub;[exact data|lia|lia]|]. rewrite loc.
  split;[eapply rng_sub;[exact shade|lia|lia]|]. split;[|exact cell].
  eapply (u8ro_read segs m _ _ (ofs/8) _ _ clean);[apply nth_error_repeat;lia|lia|reflexivity].
Qed.

Lemma handle_fields_after W R m m1 gd gi blocks p g :
  GzStateAU.gzrepA gd gi m blocks p g -> gz_fpA R p ->
  munch W m m1 -> wmono segs m m1 -> disjoint_from W p 248 ->
  (forall x, SHB<=x<HIGHMEM_LO -> outside W x) ->
  field R m1 p 24 (gz_mode g) /\ field R m1 p 120 (gz_err g) /\
  field R m1 p 76 (gz_again g) /\ field R m1 p 64 (gz_direct g) /\
  field R m1 p 96 (gz_level g) /\ field R m1 p 100 (gz_strategy g) /\
  (gz_s64 (gz_skip g) /\ access R m1 p 112 (C8 (wz (gz_skip g)))) /\
  (gz_u32 (gz_size g) /\ access R m1 p 40 (C4 (wz (gz_size g)))) /\
  (gz_u32 (gz_avail_in g) /\ access R m1 p 144 (C4 (wz (gz_avail_in g)))).
Proof.
  intros (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
          owned & cells & _ & _ & _ & _ & ranges & _ & _ & _ & _ & block) fp changes mono separate shadows.
  assert (nonneg:0<=p) by (destruct block as (_ & _ & addr);unfold amem_rng,HIGHMEM_LO in addr;lia).
  pose proof (gz_blkA_munch W m m1 p nonneg shadows block changes) as block1.
  pose proof (rw_cells_transport segs W m m1 p _ cells changes mono separate) as cells1.
  destruct ranges as (_ & _ & mode & _ & size & _ & direct & _ & _ & again & _ & _ & _ & level & strategy & _ & _ & skip & err & avail & _).
  let obtain n := split;[assumption|];eapply access_at;[exact block1|exact fp|lia|cbn [csize];lia|exact (G_gzrep_fields.rw_cells_nth1 _ _ _ _ n _ cells1 eq_refl)] in
  split;[obtain 4%nat|split;[obtain 23%nat|split;[obtain 14%nat|
    split;[obtain 11%nat|split;[obtain 18%nat|split;[obtain 19%nat|split;[obtain 22%nat|
      split;[obtain 7%nat|obtain 27%nat]]]]]]]].
Qed.

Lemma signed_eqb x y : -2^63<=x<2^63 -> -2^63<=y<2^63 ->
  bv_eqb (wz x) (wz y) = (x =? y).
Proof.
  intros X Y. rewrite bv_eqb_Z,!unsigned_lit_wrap. destruct (Z.eqb_spec x y) as [->|different].
  - apply Z.eqb_refl.
  - apply Z.eqb_neq. intro equal. Z.div_mod_to_equations. lia.
Qed.

Section Guard.
  Context {rc:runConstT}.
  Variables (R:footprint) (Q:machine_state -> Prop) (m:word -> option byte) (F:bvmap 5 word) (fc:bv 32).
  Variables ra sp gp tp t0 t1 t2 s0 s1 lv sv a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word.
  Variables p mode err again direct : Z.
  Local Notation ev pc regs := (evtF segs R Q (MS regs F pc fc None m (seg_rom segs))).
  Local Notation pc n := (wz (addr! (AddrAUS.f_gzsetparams+n))).
  Local Notation reg link r0 r1 arg0 arg1 arg2 arg3 arg4 r2 r4 r5 r6 :=
    (mkR link sp gp tp t0 t1 t2 r0 r1 arg0 arg1 arg2 arg3 arg4 a5 a6 a7 r2 s3 r4 r5 r6 s7 s8 s9 s10 s11 t3 t4 t5 t6).
  Local Notation denied := (mode<>31153 \/ (err<>0 /\ again=0) \/ direct<>0).
  Local Notation image_range := (rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo)).

  Theorem run :
    0 < p -> p+248 <= 2^47 -> p mod 8=0 -> shbase_ok segs m -> image_range ->
    field R m p 24 mode -> field R m p 120 err -> field R m p 76 again -> field R m p 64 direct ->
    (denied -> forall rs0 rs6 arg3 arg4,
      ev (pc (0x200+8)) (reg ra rs0 s1 (wz (-2)) lv sv arg3 arg4 s2 (wz p) (wz SHB) rs6)) ->
    (mode=31153 -> (err=0 \/ again<>0) -> direct=0 ->
      ev (wz AddrAUS.f_gz_error) (reg (pc (0xd0+8)) (wz (p+120)) sv (wz p) (wz 0) (wz 0)
        (wz 0) (wz 0) lv (wz p) (wz SHB) (wz (shadow_of (p+120))))) ->
    ev (pc 0x28) (reg ra s0 s1 (wz p) lv sv a3 a4 s2 s4 s5 s6).
  Proof.
    intros pos bound aligned (got & base) img (mr & rm & sm & xm & cm) (er & re & se & xe & ce)
      (ar & rr & sr & xr & cr) (dr & rd & sd & xd & cd) reject accept.
    unfold gz_s32 in mr,er,ar,dr. change (rng R (p+24) 4) in rm. change (rng R (p+120) 4) in re.
    change (rng R (p+76) 4) in rr. change (rng R (p+64) 4) in rd.
    unfold shadow_of in *. unfold A_SHGOT,A_SHVAR in got,base.
    do 3 zstep. brF_f nonnull.
    zstep. rewrite land7_mod8 by lia. zstep. if_false.
    do 8 zstep. if_false. zstep. rewrite (F_fmt_fp_lib.sx32_lit mode) by lia. do 3 zstep.
    rewrite signed_eqb by lia. destruct (Z.eqb_spec mode 31153) as [->|wrong].
    2: { cbn [negb]. apply reject. auto. }
    cbn [negb]. do 5 zstep. if_false. zstep. rewrite (F_fmt_fp_lib.sx32_lit err) by lia. zstep.
    assert (next : forall a b, (err=0 \/ again<>0) ->
      ev (pc (0x9c+8)) (reg ra (wz (p+120)) s1 (wz (-2)) lv sv a b s2 (wz p) (wz SHB)
        (wz (Z.shiftr (p+120) 3 + SHB)))).
    { intros a b good. do 5 zstep. if_false. zstep. rewrite (F_fmt_fp_lib.sx32_lit direct) by lia. zstep.
      rewrite signed_eqb by lia. destruct (Z.eqb_spec direct 0) as [->|wrong].
      - cbn [negb]. do 6 zstep. apply accept;auto.
      - cbn [negb]. apply reject. auto. }
    rewrite signed_eqb by lia. destruct (Z.eqb_spec err 0) as [->|active].
    -  apply next. auto.
    -  do 5 zstep. if_false. zstep. rewrite (F_fmt_fp_lib.sx32_lit again) by lia. zstep.
      rewrite signed_eqb by lia. destruct (Z.eqb_spec again 0) as [->|retry].
      + apply reject. auto.
      +  apply next. auto.
  Qed.
End Guard.
