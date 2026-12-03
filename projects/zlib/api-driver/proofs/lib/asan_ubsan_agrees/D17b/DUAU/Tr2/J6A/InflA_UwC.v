(*            (shared C5               , rules                ):                              ,                 11-15 text                           (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                             1 border Require(s) re-pointed at the twin's D17b/ texts, 8 line(s) changed; nothing else differs *)
(* b2 (                ), seat of             ,             the both image's edition of                 (ASan text md5                                 ): its Require lines and qualified names point at Both/, and the numbers of its rules are re-ported (            has every changed line,              every number in the image's range). Comments below are the ASan text's and may name ASan numbers. *)
(* inflate() on ASan, G6 (g-residue,           ): updatewindow's window copy on byte lists (pc-inflate's
   A_updwinStmt.uw_out, DU's H_uwrunU text) is the model's on arrays (J6U/UpdWin6.uwc), when the window is set:
   uw_out_uwc gives the new whave / wnext and the window's bytes. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require UpdWin6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_updwinStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_UwB.
Import ListNotations.
Local Open Scope Z_scope.

Lemma fbytes_ext : forall f g n, (forall i, 0 <= i < n -> f i = g i) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_UwB.fbytes f n = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_UwB.fbytes g n.
Proof.
  intros f g n H. unfold fbytes. apply map_ext_in. intros i Hi. apply in_seq in Hi. rewrite H by lia. reflexivity.
Qed.

(* i below k reads the same in firstn k l and l *)
Lemma nth_firstn_lt : forall {X} (l : list X) k i, (i < k)%nat -> (k <= length l)%nat ->
  nth_error (firstn k l) i = nth_error l i.
Proof.
  intros X l k i Hi Hk. rewrite <- (firstn_skipn k l) at 2.
  rewrite nth_error_app1; [reflexivity|]. rewrite length_firstn. lia.
Qed.

Lemma lblit_fbytes : forall d g o n ws, 0 <= o -> 0 <= n -> o + n <= ws ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_updwinStmt.lblit (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_UwB.fbytes d ws) (Z.to_nat o) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_UwB.fbytes g n) =
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_UwB.fbytes (fun i => if (o <=? i) && (i <? o + n) then g (i - o) else d i) ws.
Proof.
  intros d g o n ws Ho Hn Hw. apply nth_error_ext. intros i. unfold A_updwinStmt.lblit.
  destruct (Nat.lt_ge_cases i (Z.to_nat ws)) as [Hi|Hi].
  - rewrite (fbytes_nth _ ws i Hi).
    destruct (Nat.lt_ge_cases i (Z.to_nat o)) as [Hio|Hio].
    + rewrite nth_error_app1 by (rewrite length_firstn, fbytes_length; lia).
      rewrite nth_firstn_lt by (rewrite ?fbytes_length; lia). rewrite fbytes_nth by exact Hi.
      replace ((o <=? Z.of_nat i) && (Z.of_nat i <? o + n))%bool with false by (symmetry; apply andb_false_iff; left;
        apply Z.leb_gt; lia). reflexivity.
    + assert (Lf : length (firstn (Z.to_nat o) (fbytes d ws)) = Z.to_nat o)
        by (rewrite length_firstn, fbytes_length; lia).
      rewrite nth_error_app2 by lia. rewrite Lf.
      destruct (Nat.lt_ge_cases (i - Z.to_nat o) (Z.to_nat n)) as [Hin|Hin].
      * rewrite nth_error_app1 by (rewrite fbytes_length; exact Hin).
        rewrite fbytes_nth by exact Hin.
        replace ((o <=? Z.of_nat i) && (Z.of_nat i <? o + n))%bool with true by (symmetry; apply andb_true_iff;
          split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
        do 2 f_equal. f_equal; lia.
      * rewrite nth_error_app2 by (rewrite fbytes_length; exact Hin).
        rewrite nth_error_skipn. rewrite !fbytes_length. rewrite fbytes_nth by lia.
        replace ((o <=? Z.of_nat i) && (Z.of_nat i <? o + n))%bool with false by (symmetry; apply andb_false_iff;
          right; apply Z.ltb_ge; lia).
        do 2 f_equal. f_equal; lia.
  - assert (E : nth_error (fbytes (fun i0 => if (o <=? i0) && (i0 <? o + n) then g (i0 - o) else d i0) ws) i = None)
      by (apply nth_error_None; rewrite fbytes_length; lia).
    rewrite E. apply nth_error_None.
    rewrite !length_app, length_firstn, length_skipn, !fbytes_length. lia.
Qed.

Lemma blit_fbytes : forall (dst src : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr) o so n ws, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len dst = ws -> 0 <= o -> 0 <= n -> o + n <= ws ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_UwB.fbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_blit dst o src so n)) ws =
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_UwB.fbytes (fun i => if (o <=? i) && (i <? o + n) then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get src (so + (i - o)) else OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get dst i) ws.
Proof.
  intros dst src o so n ws Hl Ho Hn Hw. apply fbytes_ext. intros i Hi. rewrite arr_get_blit.
  unfold arr_inb. rewrite Hl. rewrite Z.max_r by lia.
  destruct ((o <=? i) && (i <? o + n))%bool eqn:E; [|reflexivity].
  replace ((0 <=? i) && (i <? ws))%bool with true by (symmetry; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt];
    lia). reflexivity.
Qed.

Lemma skipn_fbytes : forall g k n, 0 <= k <= n ->
  skipn (Z.to_nat k) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_UwB.fbytes g n) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_UwB.fbytes (fun i => g (k + i)) (n - k).
Proof.
  intros g k n Hk. apply nth_error_ext. intros i. rewrite nth_error_skipn.
  destruct (Nat.lt_ge_cases i (Z.to_nat (n - k))) as [Hi|Hi].
  - rewrite !fbytes_nth by lia. do 2 f_equal. f_equal; lia.
  - rewrite !(proj2 (nth_error_None _ _)) by (rewrite fbytes_length; lia). reflexivity.
Qed.

Lemma firstn_fbytes : forall g k n, 0 <= k <= n -> firstn (Z.to_nat k) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_UwB.fbytes g n) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_UwB.fbytes g k.
Proof.
  intros g k n Hk. apply nth_error_ext. intros i.
  destruct (Nat.lt_ge_cases i (Z.to_nat k)) as [Hi|Hi].
  - rewrite nth_firstn_lt by (rewrite ?fbytes_length; lia). rewrite !fbytes_nth by lia. reflexivity.
  - rewrite !(proj2 (nth_error_None _ _)); [reflexivity | | ]; rewrite ?length_firstn, ?fbytes_length; lia.
Qed.

(** the window copy: uw_out over the window's bytes and the copied output bytes [e - copy, e) is uwc's whave, wnext
    and window *)
Lemma uw_out_uwc : forall (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state) (src : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr) (e copy : Z),
  1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wbits s <= 15 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_window s) = 2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wbits s ->
  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wsize s = 0 \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wsize s = 2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wbits s) ->
  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wsize s <> 0 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wnext s <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wsize s) -> 0 <= copy ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_updwinStmt.uw_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wbits s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wsize s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_whave s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wnext s) copy
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_UwB.fbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_window s)) (2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wbits s)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_UwB.fbytes (fun i => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get src (e - copy + i)) copy)
  = (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_whave (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.UpdWin6.uwc s src e copy), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wnext (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.UpdWin6.uwc s src e copy),
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_UwB.fbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_window (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.UpdWin6.uwc s src e copy))) (2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wbits s)).
Proof.
  intros s src e copy Hwb Hlen Hws Hwn Hc0.
  assert (Hp : 2 <= 2 ^ is_wbits s) by (replace 2 with (2 ^ 1) at 1 by reflexivity; apply Z.pow_le_mono_r; lia).
  assert (E1 : is_wnext (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.UpdWin6.uw_s1 s) = (if is_wsize s =? 0 then 0 else is_wnext s)
               /\ is_whave (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.UpdWin6.uw_s1 s) = (if is_wsize s =? 0 then 0 else is_whave s)
               /\ is_window (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.UpdWin6.uw_s1 s) = is_window s)
    by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.UpdWin6.uw_s1; destruct (is_wsize s =? 0); repeat split; reflexivity).
  destruct E1 as (Ewn & Ewh & Ewin).
  assert (Hwn0 : 0 <= (if is_wsize s =? 0 then 0 else is_wnext s) <= 2 ^ is_wbits s).
  { destruct (Z.eqb_spec (is_wsize s) 0) as [Z0|Z0]; [lia|]. destruct Hws as [H|H]; [contradiction|].
    specialize (Hwn Z0). lia. }
  unfold A_updwinStmt.uw_out, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.UpdWin6.uwc, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.UpdWin6.uw_dist, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.UpdWin6.uw_ws. cbv zeta.
  rewrite Ewn, Ewh, Ewin.
  set (ws := 2 ^ is_wbits s) in *.
  set (wn := if is_wsize s =? 0 then 0 else is_wnext s) in *.
  set (wh := if is_wsize s =? 0 then 0 else is_whave s) in *.
  set (dcb := fbytes (fun i => arr_get src (e - copy + i)) copy).
  destruct (Z.leb_spec ws copy) as [Big|Small].
  - cbn [is_whave is_wnext is_window iset_whave iset_wnext iset_window]. rewrite ?Ewh, ?Ewn, ?Ewin.
    apply (f_equal2 pair); [reflexivity|].
    subst dcb. rewrite skipn_fbytes by lia. rewrite blit_fbytes by lia.
    replace (copy - (copy - ws)) with ws by lia. apply fbytes_ext. intros i Hi.
    replace ((0 <=? i) && (i <? 0 + ws))%bool with true
      by (symmetry; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
    f_equal; lia.
  - destruct (Z.leb_spec copy (ws - wn)) as [Fit|Wrap].
    + assert (Ed : (if copy <? ws - wn then copy else ws - wn) = copy) by (destruct (Z.ltb_spec copy (ws - wn)); lia).
      rewrite Ed, Z.sub_diag. cbn [Z.eqb negb].
      destruct (Z.ltb_spec wh ws) as [Lt|Ge].
      * cbn [is_whave is_wnext is_window iset_whave iset_wnext iset_window]. rewrite ?Ewh, ?Ewn, ?Ewin.
        apply (f_equal2 pair); [reflexivity|].
        subst dcb. rewrite lblit_fbytes by lia. rewrite blit_fbytes by lia. apply fbytes_ext. intros i Hi.
        destruct ((wn <=? i) && (i <? wn + copy))%bool eqn:B; [|reflexivity].
        f_equal; lia.
      * cbn [is_whave is_wnext is_window iset_whave iset_wnext iset_window]. rewrite ?Ewh, ?Ewn, ?Ewin.
        apply (f_equal2 pair); [reflexivity|].
        subst dcb. rewrite lblit_fbytes by lia. rewrite blit_fbytes by lia. apply fbytes_ext. intros i Hi.
        destruct ((wn <=? i) && (i <? wn + copy))%bool eqn:B; [|reflexivity].
        f_equal; lia.
    + assert (Ed : (if copy <? ws - wn then copy else ws - wn) = ws - wn) by (destruct (Z.ltb_spec copy (ws - wn)); lia).
      rewrite Ed. replace (copy - (ws - wn) =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbn [negb].
      cbn [is_whave is_wnext is_window iset_whave iset_wnext iset_window]. rewrite ?Ewh, ?Ewn, ?Ewin.
      apply (f_equal2 pair); [reflexivity|].
      subst dcb. rewrite firstn_fbytes by lia. rewrite skipn_fbytes by lia.
      rewrite lblit_fbytes by lia.
      change 0%nat with (Z.to_nat 0).
      rewrite lblit_fbytes by lia.
      rewrite blit_fbytes by (rewrite ?arr_len_blit; lia).
      apply fbytes_ext. intros i Hi.
      destruct ((0 <=? i) && (i <? 0 + (copy - (ws - wn))))%bool eqn:B1.
      * f_equal; lia.
      * rewrite arr_get_blit. unfold arr_inb. rewrite Hlen, Z.max_r by lia.
        replace ((0 <=? i) && (i <? ws))%bool with true
          by (symmetry; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
        rewrite andb_true_r.
        destruct ((wn <=? i) && (i <? wn + (ws - wn)))%bool eqn:B2; [|reflexivity]. f_equal; lia.
Qed.
