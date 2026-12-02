(*            , help piece (a) for U_A27 (owner          ; interface                              ):
   the PURE model lemmas of op 27 [mutate] on the frozen r2 UBSan build, image-free except the AddrU string names.
   Module D17b.DU.Tr2.Pf.U27_ML, built against       alone.

   (a1) the note line at the dsl_note call target_run+0x28f0 (ra target_run+0x28f4), for du/note_siteG_r2:
        mut_fmt (= Printf_zfmts.ZF_mutate_kind, the bytes "mutate kind=%s mode=%u src=%lu off=%lu len=%lu mask=%02x\n" + NUL),
        mut_args, mut_line (EXACTLY the znote argument of DslSpec/DslZlibD.op_mutateD l.136-138),
        mut_fmt_static, str_static_zbuf27 / str_static_raw27, mut_args_static, mut_renders, mut_fp_calls, mut_line_len,
        mut_line_bytes.  The register slots are written with the BODIES of          's U27_WC names (kstr27 (Z.b2z kfb) =
        if Z.b2z kfb =? 0 then AddrU.a_target_run_85 else AddrU.a_target_run_65; m5_len mode lenS = if mode =? 2 then lenS
        else 0; P27_FMT = AddrU.a_target_run_86): the same terms after delta, so [exact] closes the U27_WC forms.
   (a2) the copy: mut_dup (the Some value of DslPrimD.dsl_dup Lz (zfirstn newn src) 0), mut_copy (op_mutateD's copy' by
        mode, fb = fst (fill_bytes (Z.to_nat lenc) rng [])), mut_dup_eq, mut_copy_eq (to_bytes copy' = the body of
        U27_WC.out27 (Z.of_N mode) off mask lenc rng (to_bytes (zfirstn newn src)), fill vs H_fill.fb_list by
        H_fill.fill_bytes_post), mut_copy_len, mut_copy_bytes.
   Sources: plain template                        (mut_line, to_bytes / fill lemmas; the to_bytes lemmas are used from the
   built DU D17b/DU/Tr2/Sp/P_mut_model, not restated); DU D17b/DU/Tr2/Sp/PA_mut.v (mut_line_len / mut_line_bytes proof
   shape, hex2_length, bytes_ok_hex2); Common/PrintfL/Printf_zconvs.zline_mutate;          's note-site idioms. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface.
Import -(notations) ZIface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Pf Require Pf_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require H_fill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require P_mut_model PA_model PA_mut.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require KitFacts ByteFacts DslPrimD.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(* ====================================================================== *)
(** ** (a1) the note line                                                    *)
(* ====================================================================== *)
Definition mut_fmt : list Z := ZF_mutate_kind.

Definition mut_args (kfb : bool) (mode sn off lenr mask : Z) : list parg :=
  [PA_s (if kfb then s"zbuf" else s"raw"); PA_u mode; PA_lu sn; PA_lu off; PA_lu (if mode =? 2 then lenr else 0); PA_u mask].

(** EXACTLY the argument of [znote] in op_mutateD (DslZlibD l.136-138) *)
Definition mut_line (kfb : bool) (mode : N) (sn off lenr mask : Z) : list Z :=
  s"mutate kind=" ++ (if kfb then s"zbuf" else s"raw") ++ s" mode=" ++ udecN mode
    ++ s" src=" ++ udecZ sn ++ s" off=" ++ udecZ off ++ s" len=" ++ udecZ (if (mode =? 2)%N then lenr else 0)
    ++ s" mask=" ++ DslZlib.hex2 mask ++ DslZlib.nl.

Lemma mut_fmt_static : Pf_iface.fmt_static AddrU.a_target_run_86 mut_fmt = true.
Proof. vm_compute. reflexivity. Qed.

Lemma str_static_zbuf27 : Pf_iface.str_static AddrU.a_target_run_65 (s"zbuf") = true.
Proof. vm_compute. reflexivity. Qed.

Lemma str_static_raw27 : Pf_iface.str_static AddrU.a_target_run_85 (s"raw") = true.
Proof. vm_compute. reflexivity. Qed.

Lemma mut_args_static : forall (kfb : bool) (mode sn off lenS mask : Z),
  0 <= mode < 3 -> 0 < sn < 2^64 -> 0 <= off < sn -> 0 <= lenS < 2^64 -> 1 <= mask <= 255 ->
  Pf_iface.args_static
    ([Z_to_bv 64 (if Z.b2z kfb =? 0 then AddrU.a_target_run_85 else AddrU.a_target_run_65); Z_to_bv 64 mode; Z_to_bv 64 sn;
      Z_to_bv 64 off; Z_to_bv 64 (if mode =? 2 then lenS else 0); Z_to_bv 64 mask] ++ [])
    (mut_args kfb mode sn off lenS mask).
Proof.
  intros kfb mode sn off lenS mask M SN OF LS MK.
  unfold mut_args. cbn [app Pf_iface.args_static Pf_iface.arg_static].
  split; [destruct kfb; vm_compute; reflexivity|].
  rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64).
  destruct (mode =? 2).
  all: split; [split; [lia| rewrite (Z.mod_small mode) by lia; apply Z.mod_small; lia]|].
  all: split; [split; [lia| apply Z.mod_small; lia]|].
  all: split; [split; [lia| apply Z.mod_small; lia]|].
  all: split; [split; [lia| apply Z.mod_small; lia]|].
  all: split; [split; [lia| rewrite (Z.mod_small mask) by lia; apply Z.mod_small; lia]| exact I].
Qed.

Lemma mut_renders : forall (kfb : bool) (mode sn off lenS mask : Z),
  0 <= mode < 3 -> 0 < sn < 2^64 -> 0 <= off < sn -> 0 <= lenS < 2^64 -> 1 <= mask <= 255 ->
  renders mut_fmt (mut_args kfb mode sn off lenS mask) (mut_line kfb (Z.to_N mode) sn off lenS mask).
Proof.
  intros kfb mode sn off lenS mask M SN OF LS MK.
  assert (M012 : mode = 0 \/ mode = 1 \/ mode = 2) by lia.
  unfold mut_fmt, mut_args, mut_line, udecN, DslZlib.nl.
  destruct M012 as [ -> | [ -> | -> ] ]; cbn [Z.to_N Z.of_N N.eqb Z.eqb Pos.eqb].
  all: apply zline_mutate; [destruct kfb; unfold zlength; cbn [Datatypes.length DslBytes.s]; lia| lia| lia| lia| lia| lia].
Qed.

Lemma mut_fp_calls : forall (kfb : bool) (mode sn off lenS mask : Z),
  fp_calls (Datatypes.length mut_fmt) mut_fmt (mut_args kfb mode sn off lenS mask) = [].
Proof. intros. vm_compute. reflexivity. Qed.

Lemma mut_line_len : forall kfb mode sn off lenr mask, 1 <= zlength (mut_line kfb mode sn off lenr mask) <= 239.
Proof.
  intros kfb mode sn off lenr mask. unfold mut_line, zlength, DslZlib.nl. cbv delta [DslBytes.byte].
  pose proof (PA_mut.hex2_length mask) as L0. cbv delta [DslBytes.byte] in L0. generalize dependent (DslZlib.hex2 mask). intros.
  unfold udecN.
  repeat match goal with
  | |- context [udecZ ?v] =>
      let X := fresh "L" in pose proof (PA_model.udecZ_length v) as X; cbv delta [DslBytes.byte] in X; generalize dependent (udecZ v); intros
  end.
  destruct kfb; repeat rewrite length_app; cbn [DslBytes.s Datatypes.length Nat.add]; lia.
Qed.

Lemma mut_line_bytes : forall kfb mode sn off lenr mask, Forall (fun ch => 0 <= ch < 256) (mut_line kfb mode sn off lenr mask).
Proof.
  intros kfb mode sn off lenr mask. unfold mut_line, DslZlib.nl, udecN.
  repeat first [apply PA_mut.bytes_ok_hex2| apply KitFacts.bytes_ok_udecZ| apply KitFacts.bytes_ok_s| apply KitFacts.bytes_ok_nil
               | apply KitFacts.bytes_ok_app| apply KitFacts.bytes_ok_cons; [lia|]| (destruct kfb; apply KitFacts.bytes_ok_s)].
Qed.

(* ====================================================================== *)
(** ** (a2) the copy                                                         *)
(* ====================================================================== *)
(** the Some value of [DslPrimD.dsl_dup Lz (zfirstn newn src) 0] (DslPrimD l.169) *)
Definition mut_dup (newn : Z) (src : list Z) : list Z := map DslPrimD.byte_of (zfirstn newn src) ++ repeatN 0%N 0.

(** op_mutateD's [copy'] by mode (DslZlibD l.128-134), the filler as [fst (fill_bytes (Z.to_nat lenc) rng [])] *)
Definition mut_copy (mode : N) (off mask lenc rng : Z) (copy : list Z) : list Z :=
  if (mode =? 0)%N then set_nthN (Z.to_N off) copy (Z.lxor (nthN (Z.to_N off) copy 0) mask)
  else if (mode =? 2)%N then firstn (Z.to_nat off) copy ++ fst (fill_bytes (Z.to_nat lenc) rng []) ++ skipn (Z.to_nat (off + lenc)) copy
  else copy.

Lemma map_byte_of_id27 : forall l, Forall (fun b => 0 <= b < 256) l -> map DslPrimD.byte_of l = l.
Proof.
  induction l as [|b l IH]; intros H; [reflexivity|].
  pose proof (Forall_inv H) as Hb. pose proof (Forall_inv_tail H) as Hl.
  cbn [map]. rewrite (DslPrimD.byte_of_id b Hb). rewrite (IH Hl). reflexivity.
Qed.

Lemma mut_dup_eq : forall newn src, Forall (fun b => 0 <= b < 256) src -> mut_dup newn src = zfirstn newn src.
Proof.
  intros newn src HB. unfold mut_dup. rewrite KitFacts.repeatN_repeat. cbn [N.to_nat repeat]. rewrite app_nil_r.
  apply map_byte_of_id27. unfold zfirstn. apply KitFacts.bytes_ok_firstn. exact HB.
Qed.

Lemma mut_copy_facts27 : forall newn (src : list Z) off,
  Forall (fun b => 0 <= b < 256) src -> 0 <= off < newn -> newn <= zlength src ->
  Datatypes.length (zfirstn newn src) = Z.to_nat newn /\ Forall (fun b => 0 <= b < 256) (zfirstn newn src)
  /\ 0 <= nth (Z.to_nat off) (zfirstn newn src) 0 < 256.
Proof.
  intros newn src off HB OFF NL.
  assert (CL : Datatypes.length (zfirstn newn src) = Z.to_nat newn) by (unfold zfirstn; rewrite length_firstn; unfold zlength in NL; lia).
  assert (CB : Forall (fun b => 0 <= b < 256) (zfirstn newn src)) by (unfold zfirstn; apply KitFacts.bytes_ok_firstn; exact HB).
  split; [exact CL|]. split; [exact CB|].
  apply (proj1 (Forall_forall _ _) CB). apply nth_In. rewrite CL. lia.
Qed.

(** the premises of the three copy lemmas (       (a2)): src bytes < 256, 0 <= off < newn <= zlength src, mode in
    {0,1,2}, mode 2 -> newn = zlength src /\ 1 <= lenc <= newn - off, 1 <= mask <= 255 *)
  Lemma mut_copy_eq : forall (mode : N) (off mask lenc rng : Z) (src : list Z) (newn : Z),
    Forall (fun b => 0 <= b < 256) src -> 0 <= off < newn -> newn <= zlength src -> (mode < 3)%N ->
    (mode = 2%N -> newn = zlength src /\ 1 <= lenc <= newn - off) -> 1 <= mask <= 255 ->
    to_bytes (mut_copy mode off mask lenc rng (mut_dup newn src)) =
    (if Z.of_N mode =? 0
     then upd (to_bytes (zfirstn newn src)) (Z.to_nat off)
              (Z_to_bv 8 (Z.lxor (bv_unsigned (nth (Z.to_nat off) (to_bytes (zfirstn newn src)) (Z_to_bv 8 0))) mask))
     else if Z.of_N mode =? 2
     then firstn (Z.to_nat off) (to_bytes (zfirstn newn src)) ++ map (Z_to_bv 8) (H_fill.fb_list (Z.to_nat lenc) rng)
            ++ skipn (Z.to_nat lenc) (skipn (Z.to_nat off) (to_bytes (zfirstn newn src)))
     else to_bytes (zfirstn newn src)).
  Proof.
    intros mode off mask lenc rng src newn HB OFF NL M3 M2 MK.
    destruct (mut_copy_facts27 newn src off HB OFF NL) as (CL & CB & NB).
    rewrite (mut_dup_eq newn src HB).
    assert (M012 : mode = 0%N \/ mode = 1%N \/ mode = 2%N) by lia.
    unfold mut_copy.
    destruct M012 as [EM|[EM|EM]]; rewrite EM; cbn [N.eqb Z.of_N Z.eqb Pos.eqb].
    - rewrite KitFacts.set_nthN_set_nth, P_mut_model.to_bytes_set_nth, KitFacts.nthN_nth.
      replace (N.to_nat (Z.to_N off)) with (Z.to_nat off) by lia.
      rewrite P_mut_model.nth_to_bytes by (rewrite CL; lia).
      rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 8) with 256.
      rewrite (Z.mod_small _ 256 NB). reflexivity.
    - reflexivity.
    - destruct (M2 EM) as [EN LC].
      rewrite H_fill.fill_bytes_post. cbn [fst].
      rewrite !P_mut_model.to_bytes_app, P_mut_model.to_bytes_firstn, P_mut_model.to_bytes_skipn.
      rewrite skipn_skipn. replace (Z.to_nat lenc + Z.to_nat off)%nat with (Z.to_nat (off + lenc)) by lia.
      reflexivity.
  Qed.

  Lemma mut_copy_len : forall (mode : N) (off mask lenc rng : Z) (src : list Z) (newn : Z),
    Forall (fun b => 0 <= b < 256) src -> 0 <= off < newn -> newn <= zlength src -> (mode < 3)%N ->
    (mode = 2%N -> newn = zlength src /\ 1 <= lenc <= newn - off) -> 1 <= mask <= 255 ->
    zlength (mut_copy mode off mask lenc rng (mut_dup newn src)) = newn.
  Proof.
    intros mode off mask lenc rng src newn HB OFF NL M3 M2 MK.
    destruct (mut_copy_facts27 newn src off HB OFF NL) as (CL & CB & NB).
    rewrite (mut_dup_eq newn src HB).
    assert (M012 : mode = 0%N \/ mode = 1%N \/ mode = 2%N) by lia.
    unfold mut_copy, zlength.
    destruct M012 as [EM|[EM|EM]]; rewrite EM; cbn [N.eqb Pos.eqb].
    - rewrite KitFacts.length_set_nthN, CL. lia.
    - rewrite CL. lia.
    - destruct (M2 EM) as [EN LC].
      rewrite !length_app, length_firstn, length_skipn, H_fill.fill_bytes_post. cbn [fst].
      rewrite H_fill.fb_list_length, CL. lia.
  Qed.

  Lemma mut_copy_bytes : forall (mode : N) (off mask lenc rng : Z) (src : list Z) (newn : Z),
    Forall (fun b => 0 <= b < 256) src -> 0 <= off < newn -> newn <= zlength src -> (mode < 3)%N ->
    (mode = 2%N -> newn = zlength src /\ 1 <= lenc <= newn - off) -> 1 <= mask <= 255 ->
    Forall (fun b => 0 <= b < 256) (mut_copy mode off mask lenc rng (mut_dup newn src)).
  Proof.
    intros mode off mask lenc rng src newn HB OFF NL M3 M2 MK.
    destruct (mut_copy_facts27 newn src off HB OFF NL) as (CL & CB & NB).
    rewrite (mut_dup_eq newn src HB).
    assert (M012 : mode = 0%N \/ mode = 1%N \/ mode = 2%N) by lia.
    unfold mut_copy.
    destruct M012 as [EM|[EM|EM]]; rewrite EM; cbn [N.eqb Pos.eqb].
    - apply ByteFacts.bytes_ok_set_nthN; [exact CB|]. apply ByteFacts.lxor_byte; [| lia].
      rewrite KitFacts.nthN_nth. replace (N.to_nat (Z.to_N off)) with (Z.to_nat off) by lia. exact NB.
    - exact CB.
    - apply Forall_app. split; [apply KitFacts.bytes_ok_firstn; exact CB|].
      apply Forall_app. split; [exact (ByteFacts.fill_bytes_ok _ _ _ KitFacts.bytes_ok_nil)| apply ByteFacts.bytes_ok_skipn; exact CB].
  Qed.
