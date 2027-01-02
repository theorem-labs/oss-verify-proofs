(*              (Part D, the deflate top, step 2 F0a, DRAFT,           ): the BYTE-NORMAL twin. [normw X] is X with
   its window and pending_buf cells reduced to their low byte (wrap8). Memory represents those two arrays by their
   low byte only (DS6u's one-byte cells), so normw X has the same memory representation as X, and it has dsk_bytes
   by construction. Twin facts carry over to it wherever the model state's own cells are bytes: DEQs_normw.
   This replaces a bytes-preservation proof over deflate_core_g for the twin (                , F0a TWB). *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState DeflateSetters DeflateDeq.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel FillWinMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_ZdNormW () := KReplay.lz_vm "##4-I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C47Corelib4Init5Logic8eq_ind_rC!tRk6ZIface3ar!sz]2DU2Zd7ZdNormW5amap8C!vCx9ds_windowI!v=72eq00K!s@;1!tby:set!tc&!t/y?set_pending_buf!t4y>ds!t3x>!t3'ettersA!vH%_!vSf!z52normw!u,{K!v9-_!wV{!tB2F!tB3!vN%".
Local Open Scope Z_scope.

Definition amap8 (a : arr) : arr := arr_init (arr_len a) (fun i => wrap8 (arr_get a i)).
Definition normw (s : deflate_state) : deflate_state :=
  set_window (set_pending_buf s (amap8 (ds_pending_buf s))) (amap8 (ds_window s)).

Lemma amap8_len : forall a, arr_len (amap8 a) = arr_len a.
Proof. reflexivity. Qed.
Lemma amap8_get : forall a i, arr_get (amap8 a) i = wrap8 (arr_get a i).
Proof. intros a i. unfold amap8. exact (arr_get_init (arr_len a) (fun j => wrap8 (arr_get a j)) i). Qed.

Lemma wrap8_byte : forall v, 0 <= wrap8 v < 256.
Proof. intros v. unfold wrap8. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia. Qed.
Lemma wrap8_id : forall v, 0 <= v < 256 -> wrap8 v = v.
Proof. intros v H. unfold wrap8. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. apply Z.mod_small. lia. Qed.
Lemma wrap8_mod : forall v, wrap8 v mod 2 ^ 8 = v mod 2 ^ 8.
Proof. intros v. unfold wrap8. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. apply Z.mod_mod. lia. Qed.

(** one-byte cells hold the low byte: a value and its wrap8 have the same cells (any segments: U and P) *)
Lemma cells1_wrap8 : forall segs mem P n f, MemRel.cells segs mem P 1 1 n f ->
  MemRel.cells segs mem P 1 1 n (fun i => wrap8 (f i)).
Proof.
  intros segs mem P n f H i Hi. specialize (H i Hi). unfold MemRel.cell in *. rewrite H. f_equal.
  apply FillWinMem.Z_to_le_bytes_eqm. change (8 * Z.of_nat 1) with 8. symmetry. apply wrap8_mod.
Qed.

Lemma normw_window : forall s, ds_window (normw s) = amap8 (ds_window s).
Proof. ltac2:(KReplay.run1z (kr_t_ZdNormW ()) [] "##%<p%1p'2g0000g001Vg0024S10g003HS11g004US12f0O1O1S13Q!sB$65S14Q10f0Q11Q12f1O1O1O3i201apB012!sL$OQ10Q13O2Q12g006ig008J!s[$g00:0!s|%O2S15!sM$O1g00;UQ!s5'6Q!t4$!sd%=?!sU%Q13O3ei211s!t8$1o").
Qed.
Lemma normw_pending_buf : forall s, ds_pending_buf (normw s) = amap8 (ds_pending_buf s).
Proof. ltac2:(KReplay.run1z (kr_t_ZdNormW ()) [] "##%jp%1p'2g0000g001VS10g0024S11g00:0S12g008Jf0g003HS13Q12f0O1O1S14O2S15O1S16Q!sV$65S17Q11f0Q!sO%1O1O1O3i201apB0120S18Q10Q11Q14Q18g006O!s4%O2Q16g00>Lf0!s5$O6Q!tL$6iQ15Q13g004U!tJ'9O2O1g00@@!sC$9!sU%7!sq$2g00=?!sP%Q14O3ei211s!tO$1o").
Qed.

(** the byte-normal twin's whole arrays are bytes *)
Lemma normw_bytes : forall s,
  (forall i, 0 <= i < arr_len (ds_window (normw s)) -> 0 <= arr_get (ds_window (normw s)) i < 256)
  /\ (forall i, 0 <= i < arr_len (ds_pending_buf (normw s)) -> 0 <= arr_get (ds_pending_buf (normw s)) i < 256).
Proof.
  intros s. rewrite normw_window, normw_pending_buf.
  split; intros i _; rewrite amap8_get; apply wrap8_byte.
Qed.

(** a twin of s1 stays a twin after normalisation, when s1's own cells in the regions DREL relates are bytes *)
Lemma DEQs_normw : forall s1 X, ZdDeqU.DEQs s1 X ->
  (forall i, 0 <= i < ds_high_water s1 -> 0 <= arr_get (ds_window s1) i < 256) ->
  (forall i, ds_pending_out s1 <= i < ds_pending_out s1 + ds_pending s1 -> 0 <= arr_get (ds_pending_buf s1) i < 256) ->
  (forall i, ds_lit_bufsize s1 <= i < ds_lit_bufsize s1 + ds_sym_next s1 -> 0 <= arr_get (ds_pending_buf s1) i < 256) ->
  ZdDeqU.DEQs s1 (normw X).
Proof.
  intros s1 X (DR & HZ & R) BW BP BS.
  unfold ZdDeqU.DEQs. split; [| split; [| exact R]].
  - unfold DREL, DRELh in DR |- *.
    destruct DR as (CORE & MS & PM & LENS & HD & WIN & PB & SB & FL & FD & FB & PRV).
    (*                (      G12,     speed fix; statement unchanged): normw changes only the window and pending_buf, so
       only those two projections are rewritten; the other fields of normw X are X's by conversion (was: unfold normw;
       autorewrite with dsf over the whole goal, 46.9 s) *)
    unfold dcoreq in CORE |- *. rewrite ?normw_window, ?normw_pending_buf.
    rewrite !amap8_len.
    split; [exact CORE|]. split; [exact MS|]. split; [exact PM|]. split; [exact LENS|]. split; [exact HD|].
    split; [intros i Hi; rewrite amap8_get, (WIN i Hi); apply wrap8_id; apply BW; lia|].
    split; [intros i Hi; rewrite amap8_get, (PB i Hi); apply wrap8_id; apply BP; lia|].
    split; [intros i Hi; rewrite amap8_get, (SB i Hi); apply wrap8_id; apply BS; lia|].
    split; [exact FL|]. split; [exact FD|]. split; [exact FB| exact PRV].
  - (* zlib 1.4 (the HZ restatement): the pair reads the twin only through its prev, which normw keeps *)
    apply (ZdHzNewU.HZ14_by s1 X); [exact HZ | reflexivity |]. unfold normw. autorewrite with dsf. reflexivity.
Qed.
