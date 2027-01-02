(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: line citations renumbered for the licence lines added to the files they cite. *)
(* Modified by Theorem Labs, 2026-12: 1 line number in comments corrected. *)
(* Theorem Labs, 2026-10: __asan_set_shadow_f5 of omx-clap-core/fuzz_preset's ASan image, stated over the frame-area
   interface (a relation ARx with the poisoned-head set Hp). Ported from proofs/cgif/cgif_rgb_fuzzer/lib/YF8u.v
   (set_shadow_gen and its f8 stub instance) into the cgif_file-based core's names: YF8r's musl memset run is the
   core's A/AE3d.v tfib_memset, YE0v's helpers are A/AE2y.v's, YF8r.Hwx_tfa is A/AF0x.v's, and the rodata of the
   stub run comes from ARx's constant cells through A/FCxA.v rodata_ok_x.
   Image numerals: only the generated A/FCimg.v names SET_SHADOW_F5* and the core's tfib_A_musl_memset (A/AB1w.v).
   The stub run reads the stub's words from the image, and f5_rodata_chk checks the GOT chain against the core's
   constant cells (A/AF0m.v Tfib_const), so a wrong numeral cannot survive the build. *)
(* Scope (a Theorem Labs lane, 2026-10-28 23:34Z): this is the fs_iface form, the statement of record for units whose allocator
   invariant is NOT cgif's AR (preset's ARcf, fuzz_state's ARU) and for classes with no released cgif walk. A unit
   whose invariant IS cgif's AR should take the released AR-form walk (cgif_file A/AF0s.v, AF0u.v and their kin,
   relocated) and, if it needs this shape, obtain it through FCiface.fs_iface_AR plus
   FCiface.astack_malloc_realizes_of_x (FCiface.v:170-202, Qed) for the malloc contracts; for set_shadow the AR form is the _x
   form at AR_nohp by definition (cgif_rgb YG0e.v:48 with AR). *)
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.Reusable Require YZ00.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import
BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.Reusable Require Import
YK11 YK0h YK0i YK14 YK1b YK1a YK15 YK18 YK0k YK0s YK0n YP0n YK1d.
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.Reusable Require Import
YP0m YP0e YP09 YP02 YP0l YP0k YP06 YP08 YP03 YP04 YP0g YP01.
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.Reusable Require Import YN3v YI04.
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.Reusable Require Import YG0v.
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.Reusable Require Import YK04 YA0i YA0n YA0o YA0p YA0q.
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.Reusable Require Import
YG00 YG0a YG01 YG0f YG0n YG0d YG0t.
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.Reusable Require Import FCiface.
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.A Require Import AB1v AB1w AE34 AF0m AF0x AE2y AE3d FCimg FCxA.
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.Reusable Require Import YN32.
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.Reusable Require Import YM05.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Set Warnings "-abstract-large-number".
Open Scope bv_scope.
Open Scope Z_scope.
(* The stub: its words, read from the image, and its GOT chain (slot -> pointer cell -> memset). *)
Definition f5_ranges : list (Z * nat) := [(SET_SHADOW_F5, SET_SHADOW_F5_WORDS)].
Definition tbl_f5 : ctable := Eval vm_compute in build_ranges f5_ranges TEmpty.
Lemma tbl_f5_eq : tbl_f5 = build_ranges f5_ranges TEmpty. Proof. vm_cast_no_check (eq_refl tbl_f5). Qed.
Lemma tbl_f5_ok : table_ok tfibsegs tbl_f5.
Proof. rewrite tbl_f5_eq. apply build_ranges_ok; [unfold f5_ranges; repeat constructor; unfold SET_SHADOW_F5; cbn; lia | apply table_ok_empty]. Qed.
Definition f5_rodata : list (Z * Z * list (Z * BinNums.N * Z)) :=
[(SET_SHADOW_F5_GOT, 8, [(0, 8%N, SET_SHADOW_F5_PTR)]); (SET_SHADOW_F5_PTR, 8, [(0, 8%N, SET_SHADOW_F5_TARGET)])].
Lemma f5_rodata_chk : forall ly, rodata_chk ly f5_rodata = true.
Proof. intros ly. vm_compute. reflexivity. Qed.
Section c. Context {fx : YK11.FPState} {rc : YM05.RunCeil}.
Definition RUN (s : sstate) := sym_runN tfibsegs tbl_f5 FUEL s.
Definition ss_ent (pc : Z) : sstate := mkSS pc sr_atoms (map ro_region f5_rodata) None (mkFacts [] [] []).
Definition e_f5 : sstate := Eval vm_compute in fst (RUN (ss_ent SET_SHADOW_F5)).
Lemma r_f5 : RUN (ss_ent SET_SHADOW_F5) = (e_f5, RS_stopped SR_fetch).
Proof. vm_cast_no_check (@eq_refl _ (e_f5, RS_stopped SR_fetch)). Qed.
Definition keep_regs : list Z := [1; 2; 3; 4; 8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27; 10].
Definition stub_shape (ss : sstate) (v : Z) : bool :=
(ss_pc ss =? tfib_A_musl_memset) && (match ss_resv ss with None => true | _ => false end) &&
sv_eqb (sr_get (ss_regs ss) 11%bv) (SLit v) && sv_eqb (sr_get (ss_regs ss) 12%bv) (SOff 11 0) &&
forallb (fun r => sv_eqb (sr_get (ss_regs ss) (Z_to_bv 5 r)) (SOff (Z.to_nat r) 0)) keep_regs.
Lemma shape_f5 : stub_shape e_f5 0xf5 = true. Proof. vm_compute. reflexivity. Qed.
Lemma f5_phase : forall (W : world tfibsegs) E ss ss' st ms md,
st_ok tfibsegs E ss (restrict (w_H W) ms) -> sym_runN tfibsegs tbl_f5 FUEL ss = (ss', st) ->
SRr tfibsegs W (mkCfg ms md)
(fun W' c' => W' = W /\ exists ms1 mat1, c' = mkCfg ms1 (with_vm_backing (m_vm_lazy md) mat1 md) /\
match st with RS_ecall => st_ok_ecall tfibsegs E ss' (restrict (w_H W) ms1) | _ => st_ok tfibsegs E ss' (restrict (w_H W) ms1) end /\
frame_of E (ss_mem ss) (ms_mem ms) (ms_mem ms1) /\ frame_of E (ss_mem ss) (mrestrict (w_H W) (ms_mem ms)) (mrestrict (w_H W) (ms_mem ms1))).
Proof.
intros W E ss ss' st ms md HS Hrun.
eapply (SRr_run_gen tfibsegs tbl_f5 tbl_f5_ok AF0x.Hwx_tfa W FUEL E ss ss' st ms md _ HS Hrun).
intros ms1 mat1 HS1 HF HFr. apply SRr_ret. split; [reflexivity|]. exists ms1, mat1. split; [reflexivity|].
split; [exact HS1|]. split; [exact HF | exact HFr].
Qed.
Section d.
Variable B : asyms.
Variable ARx : alayout -> astate -> list Z -> world tfibsegs -> (word -> option byte) -> Model -> Prop.
Hypothesis FI : fs_iface tfibsegs B ARx.
Hypothesis TB : TfibSyms B.
Variables (pc v : Z) (e1 : sstate).
Hypothesis Hrun : RUN (ss_ent pc) = (e1, RS_stopped SR_fetch).
Hypothesis Hshape : stub_shape e1 v = true.
Hypothesis Hv : 0 <= v < 256.
Theorem set_shadow_gen_x_P : forall (Pm : (word -> option byte) -> Prop),
(forall (H : word -> bool) E ss (ms : machine_state) (m' : word -> option byte),
Pm (ms_mem ms) -> st_ok tfibsegs E ss (restrict H ms) -> frame_of E (ss_mem ss) (ms_mem ms) m' -> Pm m') ->
(forall (H : word -> bool) (m : word -> option byte) (ms ms' : machine_state),
Pm m -> msteps tfibsegs ms ms' -> ms_mem ms = mrestrict H m -> Pm (munrestrict H m (ms_mem ms'))) ->
forall ly S Hp (W : world tfibsegs) regs mem md cid pos q n,
ecall_pre_x tfibsegs B ARx ly S Hp W regs mem md -> In (cid, pos) (frames S) ->
getr regs 10 = w64 q -> getr regs 11 = w64 n -> 0 < n ->
shadow_addr (frame_addr ly cid pos) <= q -> q + n <= shadow_addr (frame_addr ly cid pos) + fs_frame_bytes cid / 8 ->
SRr tfibsegs W (cfg_at tfibsegs pc regs mem md)
(fun W' c' => W' = W /\ exists regs' mem' md',
c' = cfg_at tfibsegs (raZ regs) regs' mem' md' /\
ARx ly S Hp W mem' md' /\ aregs_preserved regs regs' /\ same_but_materialized md md' /\
(forall i, 0 <= i < n -> aview tfibsegs (w_H W) mem' (q + i) = Some v) /\
(forall a, 0 <= a < 2 ^ 64 -> ~ (q <= a < q + n) -> aview tfibsegs (w_H W) mem' a = aview tfibsegs (w_H W) mem a) /\
(forall a, spZ regs - ESTACK <= a < spZ regs -> apresent (w_H W) mem' a) /\
(forall a, apresent (w_H W) mem a -> apresent (w_H W) mem' a) /\
(Pm mem -> Pm mem')).
Proof.
intros Pm HPm HPr ly S Hp W regs mem md cid pos q n HPRE Hin G10 G11 Hn Hq1 Hq2.
pose proof HPRE as (HAR & Hra & Hal16 & Hslo & Htop & HpresE & Hgp & Htp).
pose proof AF0x.Hwx_tfa as Hwx.
set (H := w_H W) in *.
destruct (fi_frames _ _ _ FI ly S Hp W mem md cid pos HAR Hin) as (_ & Happ & _ & Hsh).
set (fa := frame_addr ly cid pos) in *. set (fb := fs_frame_bytes cid) in *.
assert (PR : forall a, q <= a < q + n -> apresent H mem a /\ ~ aowned B ly S a).
{ intros a Ha. replace a with (shadow_addr fa + (a - shadow_addr fa)) by lia. apply Hsh.
lia. }
assert (RNG : 0 <= q /\ q + n <= 2 ^ 46).
{ destruct Happ as [F0 F1]. pose proof (proj1 (@ASAN_CEIL_range _)) as CR. unfold ASAN_CEIL in CR.
assert (F2 : fa + fb <= 2 ^ 47) by (destruct F1 as [F1 | [_ F1]]; unfold kLowShadowBeg, ASAN_CEIL in *; lia).
assert (D1 : 0 <= fa / 8 <= 2 ^ 44) by (split; [apply Z.div_pos; lia | apply Z.div_le_upper_bound; lia]).
assert (D2 : fb / 8 <= 2 ^ 44) by (apply Z.div_le_upper_bound; lia).
unfold shadow_addr, SHADOW_OFF in *. lia. }
destruct RNG as [Rlo Rhi].
set (EE := AE2y.Env regs []).
assert (EEreg : forall i (r : bv 5), Z.of_nat i = bv_unsigned r -> ew EE i = getr regs r) by (intros; apply AE2y.Env_reg; assumption).
assert (HS0 : st_ok tfibsegs EE (ss_ent pc) (restrict H (mkst regs (Z_to_bv 64 pc) mem (seg_rom tfibsegs)))).
{ rewrite restrict_mkst_fx. unfold ss_ent, EE, AE2y.Env. apply (entry_st_ok_full tfibsegs).
- apply regs_ok_Ereg.
- vm_compute. reflexivity.
- exact (rodata_ok_x B ARx FI TB f5_rodata ly S Hp W mem md _ (f5_rodata_chk ly) HAR).
- apply pairwise_disjoint_of_extents. unfold f5_rodata, ro_region, extent_of_region.
cbn [map fst snd YP09.r_base YP09.r_lo YP09.r_hi base_val zpairwise_disjoint zall_disjoint]. unfold zdisj. cbn [fst snd].
unfold SET_SHADOW_F5_GOT, SET_SHADOW_F5_PTR. repeat split; lia.
- split; [|split; exact I]. exact I. }
unfold cfg_at. change (w64 pc) with (Z_to_bv 64 pc).
eapply SRr_bind; [apply (f5_phase W EE _ _ _ _ _ HS0 Hrun)|].
cbv beta. intros W1 c1 _ (-> & ms1 & mat1 & -> & HS1 & HF1 & HFr1).
assert (MEQ1 : forall z, ms_mem ms1 z = mem z).
{ intros z. apply HF1. intros Hw. destruct (in_wrange_windows EE _ _ Hw) as (b & lo & hi & Ht & Hb).
cbn in Ht. destruct Ht as [Hq|[Hq|[]]]; injection Hq as <- <- <-; cbn [base_val] in Hb; lia. }
assert (KmA : Pm mem -> Pm (ms_mem ms1)) by (intros Hm0; exact (HPm H EE (ss_ent pc) (mkst regs (Z_to_bv 64 pc) mem (seg_rom tfibsegs)) (ms_mem ms1) Hm0 HS0 HF1)).
unfold stub_shape in Hshape. apply andb_prop in Hshape as [Hshape KR]. apply andb_prop in Hshape as [Hshape S12].
apply andb_prop in Hshape as [Hshape S11]. apply andb_prop in Hshape as [Spc Srv].
apply Z.eqb_eq in Spc. assert (Hrv : ss_resv e1 = None) by (destruct (ss_resv e1); [discriminate | reflexivity]).
apply sv_eqb_eq in S11. apply sv_eqb_eq in S12. rewrite forallb_forall in KR.
pose proof (st_ok_restrict_mkst tfibsegs H EE _ _ HS1 Hrv) as Hshape1. rewrite Spc in Hshape1.
set (regs1 := ms_regs ms1) in *. set (mem1 := ms_mem ms1) in *.
assert (KEEP1 : forall r, In r keep_regs -> getr regs1 (Z_to_bv 5 r) = getr regs (Z_to_bv 5 r)).
{ intros r Hr. unfold regs1. rewrite (st_ok_restrict_reg tfibsegs H EE e1 ms1 _ HS1). specialize (KR r Hr). apply sv_eqb_eq in KR. rewrite KR.
cbn [sv_denot]. rewrite Z.add_0_r, Z_to_bv_bv_unsigned. apply EEreg.
unfold keep_regs in Hr. cbn [In] in Hr. repeat (destruct Hr as [<- | Hr]; [reflexivity|]). destruct Hr. }
assert (A10 : getr regs1 10 = w64 q) by (rewrite <- G10; exact (KEEP1 10 ltac:(unfold keep_regs; cbn [In]; tauto))).
assert (A11 : getr regs1 11 = w64 v) by (unfold regs1; rewrite (st_ok_restrict_reg tfibsegs H EE e1 ms1 11%bv HS1), S11; reflexivity).
assert (A12 : getr regs1 12 = w64 n).
{ unfold regs1. rewrite (st_ok_restrict_reg tfibsegs H EE e1 ms1 12%bv HS1), S12. cbn [sv_denot]. rewrite Z.add_0_r, Z_to_bv_bv_unsigned, (EEreg 11%nat 11%bv eq_refl). exact G11. }
assert (A1 : getr regs1 1 = getr regs 1) by (exact (KEEP1 1 ltac:(unfold keep_regs; cbn [In]; tauto))).
assert (DW : forall a, q <= a < q + n -> writable_at tfibsegs (mrestrict H mem1) a /\ H (Z_to_bv 64 a) = false).
{ intros a Ha. destruct (PR a Ha) as [[Hh [b Hb]] _]. split; [|exact Hh].
apply AE2y.apresent_writable. split; [exact Hh|]. exists b. unfold mem1. rewrite MEQ1. exact Hb. }
set (nn := Z.to_nat n). assert (Hnn : Z.of_nat nn = n) by (subst nn; lia).
assert (SOK : store_ok tfibsegs (mrestrict H mem1) (w64 q) nn = true).
{ apply store_ok_of_all; unfold w64; rewrite unsigned_lit_small by lia; [lia|].
intros z Hz. pose proof (proj1 (DW (bv_unsigned z) ltac:(lia))) as Wz. unfold writable_at in Wz. rewrite Z_to_bv_bv_unsigned in Wz. exact Wz. }
destruct (tfib_memset (w64 q) (w64 v) (w64 n) nn (mrestrict H mem1) (seg_rom tfibsegs) regs1 A10 A11 A12
ltac:(unfold w64; rewrite unsigned_lit_small by lia; lia) SOK ltac:(unfold w64; rewrite unsigned_lit_small by lia; lia))
as (regs2 & Hms & B10 & Hkeep).
rewrite A1, Hra in Hms.
set (cb := Z_to_bv 8 (bv_unsigned (w64 v) mod 256)) in Hms.
set (m1r := mrestrict H mem1) in *. set (m2r := wbytes m1r (w64 q) (repeat cb nn)) in Hms.
set (mem2 := munrestrict H mem1 m2r).
assert (KmB : Pm mem1 -> Pm mem2) by (intros Hm0; exact (HPr H mem1 _ _ Hm0 Hms eq_refl)).
rewrite Hshape1. fold regs1 mem1.
eapply (SRr_msteps tfibsegs Hwx W); [rewrite restrict_mkst_fx; exact Hms|].
intros model' Hsbm _.
pose proof (same_but_materialized_trans _ _ _ (with_vm_backing_same md mat1) Hsbm) as HSBM.
change (unrestrict H mem1 (mkst regs2 (getr regs 1) m2r (seg_rom tfibsegs))) with (mkst regs2 (getr regs 1) mem2 (seg_rom tfibsegs)).
assert (LEN : Z.of_nat (length (repeat cb nn)) = n) by (rewrite repeat_length; exact Hnn).
assert (M2out : forall z : word, ~ (q <= bv_unsigned z < q + n) -> mem2 z = mem z).
{ intros z Hz. subst mem2 m2r. unfold munrestrict. rewrite <- (MEQ1 z). fold mem1. destruct (H z) eqn:Hh; [reflexivity|].
assert (Ew : wbytes m1r (w64 q) (repeat cb nn) z = m1r z).
{ destruct (Z_lt_le_dec (bv_unsigned z) q) as [L|L].
- apply wbytes_below; unfold w64; rewrite ?LEN, unsigned_lit_small by lia; lia.
- apply wbytes_above. unfold w64. rewrite LEN, unsigned_lit_small by lia. lia. }
rewrite Ew. subst m1r. unfold mrestrict. rewrite Hh. reflexivity. }
assert (M2in : forall i, 0 <= i < n -> mem2 (Z_to_bv 64 (q + i)) = Some cb).
{ intros i Hi. subst mem2. unfold munrestrict. rewrite (proj2 (DW (q + i) ltac:(lia))).
subst m2r. rewrite (AE2y.wbytes_inside (repeat cb nn) m1r (w64 q) (Z_to_bv 64 (q + i)));
unfold w64; rewrite ?LEN, ?unsigned_lit_small by lia; [|lia|lia].
replace (Z.to_nat (q + i - q)) with (Z.to_nat i) by lia. apply nth_error_repeat. lia. }
assert (CB : bv_unsigned cb = v).
{ subst cb. rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 8) with 256. unfold w64. rewrite unsigned_lit_small by lia. rewrite Z.mod_mod by lia. apply Z.mod_small. lia. }
assert (AVout : forall a, 0 <= a < 2 ^ 64 -> ~ (q <= a < q + n) -> aview tfibsegs H mem2 a = aview tfibsegs H mem a).
{ intros a Hr Ha. apply AF0x.aview_same. apply M2out. rewrite unsigned_lit_small by lia. exact Ha. }
assert (AVin : forall i, 0 <= i < n -> aview tfibsegs H mem2 (q + i) = Some v).
{ intros i Hi. unfold aview, mbyte, mrestrict. rewrite (proj2 (DW (q + i) ltac:(lia))), (M2in i Hi). cbn [option_map]. rewrite CB. reflexivity. }
apply SRr_ret. split; [reflexivity|]. exists regs2, mem2, model'.
pose proof (same_but_materialized_frame md model' HSBM) as MF.
split; [unfold cfg_at, raZ, w64; rewrite Z_to_bv_bv_unsigned; reflexivity|].
split; [|split; [|split; [exact HSBM|split; [exact AVin|split; [exact AVout|]]]]].
- apply (fi_frame _ _ _ FI ly S Hp W mem md mem2 model' HAR).
+ intros a Hr Hown. apply AVout; [exact Hr|]. intros Ha. exact (proj2 (PR a Ha) Hown).
+ intros a Hvw. rewrite (AE2y.aview_mod _ mem2 a). rewrite (AE2y.aview_mod _ mem a) in Hvw.
assert (Hr : 0 <= a mod 2 ^ 64 < 2 ^ 64) by (apply Z.mod_pos_bound; lia). set (a' := a mod 2 ^ 64) in *.
destruct (Z_lt_le_dec a' q) as [L1|L1]; [rewrite AVout by lia; exact Hvw|].
destruct (Z_lt_le_dec a' (q + n)) as [L2|L2]; [|rewrite AVout by lia; exact Hvw].
replace a' with (q + (a' - q)) by lia. rewrite AVin by lia. discriminate.
+ apply MF. + apply MF. + apply MF.
+ intros a Hb Hh. change (w_H W (w64 a)) with (H (Z_to_bv 64 a)) in Hh. apply M2out. unfold w64. rewrite unsigned_lit_small by (exact (AE2y.in_band_rw_u64 a Hb)).
intros Ha. rewrite (proj2 (DW a Ha)) in Hh. discriminate.
- intros r Hr.
assert (NE : forall x : bv 5, 11 <= bv_unsigned x <= 16 -> Z_to_bv 5 r <> x).
{ intros x Hx E. rewrite <- E in Hx. rewrite Z_to_bv_unsigned in Hx. unfold bv_wrap in Hx. change (bv_modulus 5) with 32 in Hx.
unfold acallee_saved in Hr. rewrite Z.mod_small in Hx by lia. lia. }
rewrite Hkeep; [apply KEEP1; unfold acallee_saved in Hr; unfold keep_regs; cbn [In]; lia | | | | | |]; apply NE; (split; apply Z.leb_le; reflexivity).
- assert (PRES : forall a, apresent H mem a -> apresent H mem2 a).
{ intros a [Hh [b Hb]].
split; [exact Hh|].
set (z := Z_to_bv 64 a) in *.
destruct (Z_lt_le_dec (bv_unsigned z) q) as [L1|L1]; [| destruct (Z_lt_le_dec (bv_unsigned z) (q + n)) as [L2|L2]].
+ exists b. rewrite M2out; [exact Hb | lia].
+ exists cb. replace z with (Z_to_bv 64 (q + (bv_unsigned z - q))) by (replace (q + (bv_unsigned z - q)) with (bv_unsigned z) by lia; apply Z_to_bv_bv_unsigned). apply M2in. lia.
+ exists b. rewrite M2out; [exact Hb | lia]. }
split; [intros a Ha; exact (PRES a (HpresE a Ha)) | split; [exact PRES | intros Hm0; exact (KmB (KmA Hm0))]].
Qed.
Theorem set_shadow_gen_x : aset_shadow_realizes_x tfibsegs B ARx pc v.
Proof.
intros ly S Hp W regs mem md cid pos q n HPRE Hin G10 G11 Hn Hq1 Hq2.
eapply SRr_mono; [exact (set_shadow_gen_x_P (fun _ => True) (fun _ _ _ _ _ _ _ _ => Logic.I) (fun _ _ _ _ _ _ _ => Logic.I)
ly S Hp W regs mem md cid pos q n HPRE Hin G10 G11 Hn Hq1 Hq2)|].
cbv beta. intros W' c' _ (-> & regs' & mem' & md' & Hc & K1 & K2 & K3 & K4 & K5 & K6 & K7 & _).
split; [reflexivity|]. exists regs', mem', md'.
exact (conj Hc (conj K1 (conj K2 (conj K3 (conj K4 (conj K5 (conj K6 K7))))))).
Qed.
End d.
(* The instance: preset's stub at SET_SHADOW_F5 jumps to musl memset with a1 = 0xf5 (r_f5, shape_f5). *)
Theorem set_shadow_f5_contract_x : forall B ARx, fs_iface tfibsegs B ARx -> TfibSyms B ->
aset_shadow_realizes_x tfibsegs B ARx SET_SHADOW_F5 0xf5.
Proof. intros B ARx FI TB. exact (set_shadow_gen_x B ARx FI TB SET_SHADOW_F5 0xf5 e_f5 r_f5 shape_f5 ltac:(lia)). Qed.
End c.
