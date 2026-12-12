(* W5AD clone (                         ,                      ): ZL2W/RtDeflKitM.v md5                                  re-imaged at zlib default allocator words (haI; ZA_ZCALLOC / ZA_ZCFREE for the harness rt_zalloc / rt_zfree) *)
(** * ZL2W.RtDeflKitM — the AX deflate bridge's model kit (              ,           ; route (V)).  NEW.
    The machine's call state against the model's (M0J.DCallRT.dc_res), the totals in the public cells, and the
    private cells' adler at 64 bits.

    - [zNA z]: the private cells' stream with its adler taken mod 2^64 (the cells hold a 64-bit word);
      [dzq_zNA]: the cells say the same of it;
    - [mcallA sa inp room tin tout z]: the machine's call state (the donor's [d]): RtDeflKitA's call record at the
      public cells' totals and the private cells' msg / data_type / adler;
    - [mcallA_setA]: at the state's own totals, msg and data_type it is the model's call state with the adler set;
    - [mcallA_RA]: under RtM0DRepA's [zrelA] (adler equal, or the state at GZIP_STATE) the machine's deflate_core
      and the model's dc_res are [RtDeflAdlerA.RA]-related: the same code, the states equal but for the stream's
      adler, equal outright once out of GZIP_STATE;
    - [dtin_dm0w] / [dtout_dm0w]: the public cells' totals are the state's own (the model's dm0w and zok). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac Arr Mem Cells.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.P.Z_kit plain_halts.P.Z_dview asan_agrees.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A Require Import Shadow ZG_dview ZG_drep ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZIface DeflateState DeflateSafe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Deflate.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Deflate.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzW.DInstance.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DRebaseStmt OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DRebaseFaces.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.M0J.Dinv6G OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DCallRT.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.DhRt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtDeflAdlerA RtDeflKitA RtM0DRepAd.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(* kitfix4 alias stage: Module AD := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflAdlerA expanded *)
(* kitfix4 alias stage: Module KA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflKitA expanded *)
(* kitfix4 alias stage: Module RDA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRepAd expanded *)
(* kitfix4 alias stage: Module DIn := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzW.DInstance expanded *)
(* kitfix4 alias stage: Module DRW := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DRebaseStmt expanded *)
(* kitfix4 alias stage: Module DRF := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DRebaseFaces expanded *)
(* kitfix4 alias stage: Module DI6G := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.Dinv6G expanded *)
(* kitfix4 alias stage: Module DCR := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DCallRT expanded *)
(* kitfix4 alias stage: Module DH := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.DhRt expanded *)
(* kitfix4 alias stage: Module RDf := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.PngModel.Deflate expanded *)
Local Notation mem := (word -> option byte).

(** ** 1. The private cells' adler at 64 bits *)
Definition zNA (z : zstrm) : zstrm :=
  ZIface.mkZS (zs_total_in z) (zs_total_out z) (zs_adler z mod 2 ^ 64) (zs_data_type z) (zs_msg z).

Lemma wz_mod64 : forall x, Z_to_bv 64 (x mod 2 ^ 64) = Z_to_bv 64 x.
Proof.
  intros x. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap.
  change (bv_modulus 64) with (2 ^ 64). apply Z.mod_mod. lia.
Qed.

Lemma dzq_zNA : forall I segs (m : mem) L z, dzq I segs m L z -> dzq I segs m L (zNA z).
Proof.
  intros I segs m L z (p3 & resv & H). exists p3, resv. unfold zs_priv_cells in *. cbn [zNA zs_msg zs_data_type zs_adler].
  rewrite wz_mod64. exact H.
Qed.

(** ** 2. The machine's call state against the model's *)
Definition mcallA (sa : deflate_state) (inp : list Z) (room tin tout : Z) (z : zstrm) : deflate_state :=
  set_strm sa (cstrm_of_call (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflKitA.callA inp room tin tout (zNA z))).

Definition dcsA (sa : deflate_state) (inp : list Z) (room : Z) : deflate_state :=
  set_strm sa (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzW.DInstance.call_strm (ds_strm sa) inp room).

Lemma dc_res_dcsA : forall sa inp room fl, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DCallRT.dc_res sa inp room fl = Deflate.deflate_core (dcsA sa inp room) fl.
Proof. reflexivity. Qed.

Lemma mcallA_setA : forall sa inp room z,
  map (fun v => v mod 256) inp = inp -> zs_msg z = cs_msg (ds_strm sa) -> zs_data_type z = cs_data_type (ds_strm sa) ->
  mcallA sa inp room (cs_total_in (ds_strm sa)) (cs_total_out (ds_strm sa)) z
  = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflAdlerA.setA (zs_adler z mod 2 ^ 64) (dcsA sa inp room).
Proof.
  intros sa inp room z EI EM ED. unfold mcallA, dcsA, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflAdlerA.setA, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzW.DInstance.call_strm, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzW.DInstance.dcall, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflKitA.callA, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflKitA.zMA, zNA.
  cbn [ZIface.zs_msg ZIface.zs_data_type ZIface.zs_adler ZIface.zs_total_in ZIface.zs_total_out].
  rewrite EI, EM, ED. reflexivity.
Qed.

Lemma dcsA_status : forall sa inp room, ds_status (dcsA sa inp room) = ds_status sa. Proof. reflexivity. Qed.
Lemma dcsA_adler : forall sa inp room, cs_adler (ds_strm (dcsA sa inp room)) = cs_adler (ds_strm sa). Proof. reflexivity. Qed.

(** THE PIECE: the machine's deflate_core is the model's dc_res up to the stream's adler *)
Lemma mcallA_RA : forall sa z inp room fl,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRepAd.zrelA sa z -> 0 <= cs_adler (ds_strm sa) < 2 ^ 64 -> map (fun v => v mod 256) inp = inp ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflAdlerA.RA (Deflate.deflate_core (mcallA sa inp room (cs_total_in (ds_strm sa)) (cs_total_out (ds_strm sa)) z) fl)
        (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DCallRT.dc_res sa inp room fl).
Proof.
  intros sa z inp room fl (EM & ED & EA) RA0 EI.
  rewrite (mcallA_setA sa inp room z EI EM ED), dc_res_dcsA.
  destruct EA as [EA|EG].
  - rewrite EA, (Z.mod_small _ _ RA0), <- (dcsA_adler sa inp room), OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflAdlerA.setA_id. apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflAdlerA.RA_refl.
  - apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflAdlerA.deflate_core_adler_gzip. rewrite dcsA_status. exact EG.
Qed.

(** ** 3. The public cells' totals are the state's own *)
Lemma dtin_dm0w : forall sa t, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DRebaseStmt.dm0w sa t -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.DhRt.rt_dtin t = cs_total_in (ds_strm sa).
Proof.
  intros sa t H. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.DhRt.rt_dtin. rewrite (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DRebaseStmt.dm0w_totalin sa t H). apply Z.mod_small.
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.M0J.Dinv6G.dinvq6G_zok sa (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DRebaseFaces.dm0w_inv sa t H)) as (Z1 & _). exact Z1.
Qed.

Lemma dtout_dm0w : forall sa t, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DRebaseStmt.dm0w sa t -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.DhRt.rt_dtout t = cs_total_out (ds_strm sa).
Proof. intros sa t H. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.DhRt.rt_dtout. symmetry. exact (proj1 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DRebaseFaces.dm0w_tout sa t H)). Qed.

Lemma adler_dm0w : forall sa t, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DRebaseStmt.dm0w sa t -> 0 <= cs_adler (ds_strm sa) < 2 ^ 64.
Proof. intros sa t H. pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.M0J.Dinv6G.dinvq6G_zok sa (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DRebaseFaces.dm0w_inv sa t H)) as (_ & _ & A & _). exact A. Qed.

(** ** 3b. Two states equal up to the stream's adler share every other stream field *)
Lemma setA_fields : forall a x,
  cs_next_in (ds_strm (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflAdlerA.setA a x)) = cs_next_in (ds_strm x) /\ cs_avail_in (ds_strm (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflAdlerA.setA a x)) = cs_avail_in (ds_strm x)
  /\ cs_total_in (ds_strm (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflAdlerA.setA a x)) = cs_total_in (ds_strm x) /\ cs_out_rev (ds_strm (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflAdlerA.setA a x)) = cs_out_rev (ds_strm x)
  /\ cs_avail_out (ds_strm (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflAdlerA.setA a x)) = cs_avail_out (ds_strm x)
  /\ cs_total_out (ds_strm (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflAdlerA.setA a x)) = cs_total_out (ds_strm x)
  /\ cs_msg (ds_strm (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflAdlerA.setA a x)) = cs_msg (ds_strm x) /\ cs_data_type (ds_strm (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflAdlerA.setA a x)) = cs_data_type (ds_strm x)
  /\ ds_status (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflAdlerA.setA a x) = ds_status x /\ ds_w_size (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflAdlerA.setA a x) = ds_w_size x
  /\ ds_hash_size (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflAdlerA.setA a x) = ds_hash_size x /\ ds_lit_bufsize (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflAdlerA.setA a x) = ds_lit_bufsize x.
Proof. intros a x. repeat split; reflexivity. Qed.

Lemma setA_back : forall x y, x = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflAdlerA.setA (cs_adler (ds_strm x)) y -> y = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflAdlerA.setA (cs_adler (ds_strm y)) x.
Proof. intros x y E. rewrite E. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflAdlerA.setA. destruct y. destruct ds_strm. reflexivity. Qed.

(** ** 4. The call's facts *)
Lemma bytes_mod_idA : forall l : list Z, Forall (fun x => 0 <= x < 256) l -> map (fun v => v mod 256) l = l.
Proof.
  induction l as [|v l IH]; intros H; [reflexivity|]. inversion H as [|? ? Hv Hl]; subst.
  cbn [map]. rewrite (Z.mod_small v 256 Hv). rewrite (IH Hl). reflexivity.
Qed.

(** the machine's call record is well formed (the donor path's and DJunk6G's premise) *)
Lemma dcall_wf_callA : forall sa t z inp room, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DRebaseStmt.dm0w sa t -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRepAd.zrelA sa z ->
  Forall (fun x => 0 <= x < 256) inp -> zlength inp < 2 ^ 31 -> 0 < room < 2 ^ 31 ->
  dcall_wf (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflKitA.callA inp room (cs_total_in (ds_strm sa)) (cs_total_out (ds_strm sa)) (zNA z)).
Proof.
  intros sa t z inp room DM (EM & ED & _) BY IL RM.
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.M0J.Dinv6G.dinvq6G_zok sa (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DRebaseFaces.dm0w_inv sa t DM)) as (Z1 & Z2 & _ & Z4).
  unfold zstrm_of_cs in Z1, Z2, Z4. cbn [ZIface.zs_total_in ZIface.zs_total_out ZIface.zs_data_type] in Z1, Z2, Z4.
  unfold dcall_wf, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflKitA.callA, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflKitA.zMA, zNA. cbn [zc_strm zc_avail_out zc_input].
  split; [| split; [lia| split; [lia| exact BY]]].
  unfold zstrm_okP. cbn [ZIface.zs_total_in ZIface.zs_total_out ZIface.zs_adler ZIface.zs_data_type].
  rewrite ED. split; [exact Z1|]. split; [exact Z2|]. split; [apply Z.mod_pos_bound; lia| exact Z4].
Qed.

(** the model's call record is well formed too *)
Lemma dcall_wf_dcall : forall sa t inp room, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DRebaseStmt.dm0w sa t ->
  Forall (fun x => 0 <= x < 256) inp -> zlength inp < 2 ^ 31 -> 0 < room < 2 ^ 31 ->
  dcall_wf (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzW.DInstance.dcall (ds_strm sa) inp room).
Proof.
  intros sa t inp room DM BY IL RM. unfold dcall_wf, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzW.DInstance.dcall. cbn [zc_strm zc_avail_out zc_input].
  rewrite (bytes_mod_idA inp BY).
  split; [exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.M0J.Dinv6G.dinvq6G_zok sa (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DRebaseFaces.dm0w_inv sa t DM))|]. split; [lia|]. split; [lia| exact BY].
Qed.
