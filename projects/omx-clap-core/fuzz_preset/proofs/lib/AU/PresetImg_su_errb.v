(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10-31: from proofs/plugin-hostd/fuzz_reply/lib/B/ReplyImg_su_errb.v (file sha256 02ad3cebc05b) onto omx-clap-core/fuzz_preset's ASan+UBSan image B' (fuzz_preset.asan-ubsan, pin d663f82d7f48, twin c90d4fa54d43); module paths changed; reply's image-instance names mapped to preset's B' instance (AGif2reply / AImg_reply -> AGif2cgif / AImg_cgif) and its row names to preset's (Reply* -> Preset*, *reply -> *preset); its 3 image numerals moved by symbol from fuzz_reply.asan-ubsan (pin 10ffb5f9202a) to B' (port_addr_check 3d2eee813cce predictions; object addresses written in decimal, jump-table offsets and list indices by the same stage map), 0 list indices re-picked, and 5 addresses named in comments; facts preset already states are cited, not restated; comment references to people and refs dropped; no other numeral changed. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the revision's launch (CONFIG_RSEQ-sized auxv, execfn, group id, launch premises); the input-owned, top-anchored launch stack; the start-up certificate per CONFIG_RSEQ flag with states computed in the build). *)
(* Theorem Labs, 2026-10-30 (a prior worker, for a Theorem Labs lane's cf layer at plugin-hostd/fuzz_reply). *)
(* Pool row img-su-errb-B (the internal working note, not in this delivery, row img-su-errb-B; the internal working note, not in this delivery): the error-message-buffer object and
   the per-class exhausted bytes read 0 at the start, at plugin-hostd/fuzz_reply's asan-ubsan image (reply B).
   The B twin of row img-su-errb-A (lib/A/PresetImg_su_errb.v):
   the same statements over B's start-up certificate.  Proves no function (kind: start-up lemma).
   They are the start witnesses of the cf layer's errb_cells_cf / exh_cell_cf (a Theorem Labs lane's frame/ERRB-EXH-DRAFT.v), stated
   here UNFOLDED because the reply tree carries no cf layer yet:
   - errb_cells_cf at init_state (errb_mapped_cf = false, data / cap / size = 0) asks that the object's cells read 0:
     the pointer cell at cf_errbuf_obj, the mutex at +16, the vector {data, capacity, size} at +32 / +40 / +48.
     cf_errbuf_obj = 0xaaf68 (CfImgB.v:33). errb_obj_zero_start covers all 56 bytes [0xaaf68, 0xaafa0).
   - exh_cell_cf at init_state (exh_mem_cf init_state c = false) asks that the byte at RegionInfo + 128 * c + cf_exh_off
     read 0 for 1 <= c <= 31. cf_exh_off = 68 (CfImgB.v:35); RegionInfo = ly_space ly + kRegionInfoOff (YG0f.v:27).
   The start is the hand-off state of YD2k.v (Section e, copied verbatim): m1 is the memory at main's arrival, read
   through the start-up certificate (YB01.v's 50 hand-off states).
   Proof route: errb_obj_zero_start - every hand-off state has KImg covering [0xaaf68, 0xaafa0) (the object is .bss,
   YB13.TFIB_BSS, untouched by init), so its bytes are the segment bytes, which are 0 (YD2k.v's finv_img_byte route);
   exh_bytes_zero_start - every hand-off state has KZero over [eSp1 + 2^37 + 65536, +4096) = [ly_space + kRegionInfoOff,
   +4096), the freshly mapped RegionInfo block (YD2k.v's Kzero / ho_zero_at route). *)
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.Reusable Require YZ00.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import
BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr.
From OSSVerify.omx_clap_core.fuzz_preset.images Require Import AsanUbsan.
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.Reusable Require Import YK11 YP09 YK00 YK04 YA0i YA0n YK0g YK0c YK0d YK0e YK0f YK09 YA01 YA0c YA0e YA0d YA02 YA0j.
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.Reusable Require Import YB12 YB1h YB13 YB01r.
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.Reusable Require Import YG00 YG01 YG0f YG0v YG0n YG0r YG0b.
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.Reusable Require Import YF0m.
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.Reusable Require Import YM05 YD1h.
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.Reusable Require Import YD1g YD2i.
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.Reusable Require Import YG0d YI04 YI00 YE00.
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.Reusable Require Import YE01 YB1v YE2k.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Set Warnings "-abstract-large-number".
Import AX2. Import AX2B. Import AX2S. Import APC. Import APG. Import APSG.
Open Scope Z_scope.

(* The error-message-buffer object, cf_errbuf_obj of CfImgB.v:33, and its extent (pointer, mutex, vector). *)
Definition ERRB_OBJ : Z := 0xaaf68.
Definition ERRB_OBJ_LEN : Z := 56.
(* The per-class exhausted byte's offset in RegionInfo, cf_exh_off of CfImgB.v:35. *)
Definition EXH_OFF : Z := 68.

(* The RegionInfo block's zero entry, as YB01.v carries it: KZero at eSp1 + 2^37 + 65536 = ly_space + kRegionInfoOff. *)
Definition RINFO_ZERO : kentry := KZero (SA YD1g.eSp1 137439019008) (ELit 4096).

Definition su_errb_check (ch : acs) : bool :=
(kn_img ch ERRB_OBJ ERRB_OBJ_LEN && kn_mem RINFO_ZERO ch)%bool.
Lemma su_errb_check_all : forallb su_errb_check HS_tfib_list_all = true.
Proof. vm_compute. reflexivity. Qed.

(* The object lies in the image's .bss: every byte's segment value is 0. *)
Lemma errb_obj_rom_zero : forall k, (k < 56)%nat ->
seg_rom tfibsegs (Z_to_bv 64 (ERRB_OBJ + Z.of_nat k)) = Some (Z_to_bv 8 0).
Proof.
intros k Hk.
do 56 (destruct k as [|k]; [vm_compute; reflexivity|]). lia.
Qed.

Section c. Context {fx : YK11.FPState}.
Section e.
Variables (sp : word) (rdraw : EntryDraw) (brk : word) (inp : ProcInput).
Hypothesis Hsp : valid_sp sp.
Hypothesis Hva : valid_argv (in_argv inp).
Variable h : nat.
Variables (ch : acs) (E : env) (R : bvmap 5 word) (FULL : word -> option byte) (model : Model).
Hypothesis Hch : HS_tfib_r (rseq_z (kb_rseq (in_kernel inp))) h = Some ch.
#[local] Notation argv := (in_argv inp).
#[local] Notation envp := (in_envp inp).
#[local] Notation uid := (in_uid inp).
#[local] Notation hw := (in_hwcap inp).
(* LPS 727298f3: the start-up invariant is abstract, as in the core sections (A/AD2i.v, A/AD1g.v),
   with the stack-top fact the drivers read; the hidden stack bytes read the input's fields. *)
Variable SINV : env -> (word -> option byte) -> Prop.
#[local] Notation argH := (YA02.argH0 sp rdraw argv envp
  (in_image_fs inp) (in_stdin inp) uid (in_gid inp) hw (in_groups inp) (in_net inp)
  (in_nofile inp) (in_sigmask inp) (in_urandom inp) (in_tmp inp) (in_kernel inp) (in_execfn inp) (in_sigpipe_default inp)).
#[local] Notation TOP := (YA02.TOP sp).
#[local] Notation LIM := YA02.LIMIT.
Hypothesis SINV_sp0 : forall E' M, SINV E' M -> uE E' e_sp0 = TOP + 8388608.
Hypothesis HC : cs_ok TSEGS TFIB LIM TOP SINV argH (in_fs inp) E ch R FULL model.
Context {rc : YM05.RunCeil}.
(* the core sections' lemmas, applied through those of their binders in Section order (A/AD2i.v,
   A/AD1g.v) that this section has *)
Ltac instS H := try specialize (H fx); try specialize (H sp); try specialize (H rdraw); try specialize (H brk);
try specialize (H inp); try specialize (H Hsp); try specialize (H Hva); try specialize (H h); try specialize (H ch);
try specialize (H E); try specialize (H R); try specialize (H FULL); try specialize (H model); try specialize (H Hch);
try specialize (H SINV); try specialize (H SINV_sp0); try specialize (H HC); try specialize (H rc).
#[local] Notation MR := (Mr TFIB TOP argH E ch model FULL).
#[local] Notation m1 := (mrestrict (YD2i.H1 sp rdraw inp ch E model) FULL).
#[local] Notation u := (uE E).
Let CHK : su_errb_check ch = true := proj1 (forallb_forall _ _) su_errb_check_all ch (HS_tfib_r_In _ h ch Hch).
Let MRm1 := YD2i.mbyte_MR_m1 sp rdraw inp Hsp Hva ch E FULL model.

(* errb_cells_cf's cells at the start: the 56 bytes of the error-message-buffer object read 0. *)
Theorem errb_obj_zero_start : val_mem tfibsegs m1 ERRB_OBJ 56 0.
Proof.
pose proof CHK as H. unfold su_errb_check in H. apply andb_prop in H as [Kimg _].
intros k Hk.
unfold kn_img in Kimg. apply existsb_exists in Kimg as (K & HK & HKb).
destruct K as [| | |lo hi| | | | | |]; try discriminate HKb. apply andb_prop in HKb as [K1 K2]. apply Z.leb_le in K1. apply Z.leb_le in K2.
pose proof (proj1 (Forall_forall _ _) (ho_know TSEGS TFIB LIM TOP SINV argH (in_fs inp) E ch R FULL model HC) _ HK) as (_ & _ & Hnone).
unfold ERRB_OBJ, ERRB_OBJ_LEN in *.
pose proof (Hnone (0xaaf68 + Z.of_nat k) ltac:(lia)) as X.
pose proof (errb_obj_rom_zero k Hk) as Hs. unfold ERRB_OBJ in Hs.
assert (Hb : mbyte TSEGS MR (0xaaf68 + Z.of_nat k) = Some (Z_to_bv 8 0)) by (unfold mbyte; rewrite X; exact Hs).
change tfibsegs with TSEGS. rewrite (MRm1 _ _ Hb).
f_equal. f_equal. unfold YO0f.le_byte. rewrite Z.mod_0_l, Z.shiftr_0_l by (apply Z.pow_nonzero; lia). reflexivity.
Qed.

(* exh_cell_cf's cells at the start: for every class 1 .. 31, the exhausted byte RegionInfo + 128 * c + 68 reads 0. *)
Theorem exh_bytes_zero_start : forall c, 1 <= c <= 31 ->
val_mem tfibsegs m1 (ly_space (YD1g.ly0 ch E model) + kRegionInfoOff + 128 * c + EXH_OFF) 1 0.
Proof.
intros c Hc.
pose proof CHK as H. unfold su_errb_check in H. apply andb_prop in H as [_ Kzero].
pose proof ltac:(let L := fresh in pose proof (@YD1g.uSp) as L; instS L; exact L) as (S1 & _).
intros k Hk. destruct k as [|k]; [|lia]. cbn [Z.of_nat]. rewrite Z.add_0_r.
pose proof (ho_zero_at TSEGS TFIB LIM TOP SINV argH (in_fs inp) E ch R FULL model HC _ _ Kzero (128 * c + 68)) as Z0.
unfold elenZ, estart in Z0. cbn [a_base a_off edenot] in Z0. rewrite u64_lit in Z0 by lia.
try fold (u YD1g.eSp1) in Z0.
specialize (Z0 ltac:(lia)).
cbn [YD1g.ly0 ly_space]. rewrite S1. unfold kRegionInfoOff, EXH_OFF.
replace (u YD1g.eSp1 + 65536 + 2 ^ 37 + 128 * c + 68) with (u YD1g.eSp1 + 137439019008 + (128 * c + 68)) by lia.
change tfibsegs with TSEGS. unfold mbyte. rewrite (YD2i.MR_m1 sp rdraw inp ch E FULL model _ _ Z0).
all: f_equal; f_equal; unfold YO0f.le_byte; rewrite Z.mod_0_l, Z.shiftr_0_l by (apply Z.pow_nonzero; lia); reflexivity.
Qed.
End e.
End c.
