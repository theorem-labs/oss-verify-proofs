(*              (inflate() G6 the header layer, H4 EXT-H,           ): the record at inflate's return, from J6A's
   to the DSL's representation. The twin of       's                              on the ASan image: A_infwStmt.hrepA of
   the exit record g' from InflHdSA.hrepA6 at the struct address H, ZiHdKept.hrel g g', the entry's hrepA of g (its
   cells' writability, carried by wmono) and the buffer addresses hb the entry files (A_infwHJRe.hb_ofA). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiHdKept.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflHdSA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwHJRe.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).   
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).

(** a byte buffer's J6A cells are its overlay read (ICall6.cells_holds on the ASan image) *)
Lemma cells_rdnA : forall (m : mem) a zs, 0 <= a -> a + zlength zs <= 2 ^ 64 ->
  cells s6a_segs m a 1 1 (zlength zs) (fun i => nth (Z.to_nat i) zs 0) ->
  rdn s6a_segs m (Z_to_bv 64 a) (length zs) = Some (map (fun z => Z_to_bv 8 z) zs).
Proof.
  intros m a zs Ha. unfold cells, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell. change (zw) with (Z_to_bv 64). revert a Ha.
  induction zs as [|z zs IH]; intros a Ha Hl H; [reflexivity|].
  cbn [length rdn map]. unfold zlength in *. cbn [length] in Hl, H.
  pose proof (H 0 ltac:(lia)) as H0. rewrite Z.mul_0_r, Z.add_0_r in H0. cbn [rdn Z_to_le_bytes Z.to_nat nth] in H0.
  destruct (match m (Z_to_bv 64 a) with Some b => Some b | None => seg_rom s6a_segs (Z_to_bv 64 a) end) as [b|];
    [| discriminate].
  injection H0 as <-.
  specialize (IH (a + 1) ltac:(lia) ltac:(lia)).
  replace (Z_to_bv 64 a + 1)%bv with (Z_to_bv 64 (a + 1)).
  2:{ change (Z_to_bv 64 (a + 1)) with (zw (a + Z.of_nat 1)). rewrite zw_add_nat. reflexivity. }
  rewrite IH; [reflexivity|].
  intros i Hi. specialize (H (i + 1) ltac:(lia)). replace (a + 1 + 1 * i) with (a + 1 * (i + 1)) by lia.
  replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) in H by lia. cbn [nth] in H. exact H.
Qed.

(** a byte buffer's DSL cells at the exit: the entry's writability, the exit's bytes (same length) *)
Lemma rw_zbytes_exitA : forall (m m' : mem) p (l l' : list Z),
  rw_cells psegs m p [ZtRepA.zbytesA l] -> wmono psegs m m' -> length l' = length l ->
  rdn s6a_segs m' (Z_to_bv 64 p) (length l') = Some (map (fun z => Z_to_bv 8 z) l') ->
  rw_cells psegs m' p [ZtRepA.zbytesA l'].
Proof.
  intros m m' p l l' RW WM EL HO. unfold ZtRepA.zbytesA in *.
  pose proof RW as [_ W1]. cbn [cells_size csize Nat.add] in W1. rewrite Nat.add_0_r in W1.
  change (map (fun v => Z_to_bv 8 v) l') with (to_bytes l').
  split; [split|].
  - cbn [cells_wf cell_wf]. unfold to_bytes. rewrite length_map. split; [reflexivity| exact I].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. pose proof W1 as (W0 & W2 & _).
    apply CellBridge.ov_bytes_at; [exact W0| unfold to_bytes; rewrite length_map; lia|].
    unfold to_bytes. rewrite length_map. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.ov_rdn. exact HO.
  - cbn [cells_size csize Nat.add]. rewrite Nat.add_0_r. rewrite EL. exact (wr_at_transport psegs m m' p _ W1 WM).
Qed.

(** one buffer at the exit (a kept buffer keeps its length: hrepA6 bounds it below 2^16) *)
Lemma obuf_exitA : forall (m m' : mem) HA key (o o' : option (list Z)) p,
  A_infwStmt.obuf_cells0A m HA key o -> ZtRepA.obuf_ptrA HA key o p -> wmono psegs m m' -> ZiHdKept.bk o o' ->
  InflHdSA.obufA m' p o' -> A_infwStmt.obuf_cells0A m' HA key o'.
Proof.
  intros m m' HA key o [l'|] p OC OP WM K B6; [| exact I].
  destruct K as (l & -> & EL).
  destruct OC as (p0 & HP & RW & P0 & PB & PL & BY). cbn in OP. rewrite OP in HP. injection HP as <-.
  destruct B6 as (B0 & B63 & B16 & BOI & BAM & BF & BC & BM & BW). unfold zlength in *.
  assert (EL' : length l' = length l) by (destruct EL as [E|(_ & E)]; [exact E| lia]).
  pose proof (cells_rdnA m' p l' ltac:(lia) ltac:(unfold zlength; lia) BC) as HO.
  exists p. split; [exact OP|]. split; [exact (rw_zbytes_exitA m m' p l l' RW WM EL' HO)|].
  split; [exact P0|]. split; [lia|]. split; [lia| exact BF].
Qed.

(** a buffer's pointer after a call: the filed one while the field is present, Z_NULL once cleared *)
Lemma obuf_ptr_bkA : forall HA key (o o' : option (list Z)) p,
  ZtRepA.obuf_ptrA HA key o p -> ZiHdKept.bk o o' -> ZtRepA.obuf_ptrA HA key o' (InflHdSA.optrA p o').
Proof.
  intros HA key o [l'|] p OP K; cbn; [| reflexivity].
  destruct K as (l & -> & _). exact OP.
Qed.

Lemma cell_rw8A : forall (m m' : mem) a v (x : word), rw_cells psegs m a [C8 x] -> wmono psegs m m' ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell s6a_segs m' a 8 v -> rw_cells psegs m' a [C8 (Z_to_bv 64 v)].
Proof.
  intros m m' a v x [_ W] WM C. pose proof W as (W0 & W1 & _). cbn [cells_size csize Nat.add] in W1.
  split; [| exact (wr_at_transport psegs m m' a _ W WM)].
  apply CellBridge.cell_ro_cells_C8; [exact C | exact W0 | lia].
Qed.

Lemma cell_rw4A : forall (m m' : mem) a v (x : word), rw_cells psegs m a [C4 x] -> wmono psegs m m' ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell s6a_segs m' a 4 v -> rw_cells psegs m' a [C4 (Z_to_bv 64 v)].
Proof.
  intros m m' a v x [_ W] WM C. pose proof W as (W0 & W1 & _). cbn [cells_size csize Nat.add] in W1.
  split; [| exact (wr_at_transport psegs m m' a _ W WM)].
  apply CellBridge.cell_ro_cells_C4; [exact C | exact W0 | lia].
Qed.

(** the record at the exit (ZiInflHdXU.du_hrep_of6's twin) *)
Lemma hrepA_of6A : forall (m m' : mem) HA id H (g g' : gz_header) hb,
  A_infwStmt.hrepA m HA id g -> HA id = Some H -> wmono psegs m m' -> A_infwHJRe.hb_ofA HA id g hb ->
  InflHdSA.hrepA6 m' H hb g' -> ZiHdKept.hrel g g' -> A_infwStmt.hrepA m' HA id g'.
Proof.
  intros m m' HA id H g g' [hx hn hc] (ID0 & (s & HS & GC) & OX & ON & OCm) EH WM (PX & PN & PC) R6 HR.
  cbn [InflHdSA.hba_x InflHdSA.hba_n InflHdSA.hba_c] in *.
  rewrite EH in HS. injection HS as Es. subst s.
  destruct GC as (S0 & S8 & S256 & ex & nm & cm & QX & QN & QC & C0 & C8 & C16 & C20 & C24 & C32 & C36 & C40 & C48 & C56
                  & C64 & C68 & C72 & _).
  destruct R6 as (_ & _ & _ & _ & _ & _ & _ & D0 & D8 & D16 & D20 & D24 & D32 & D36 & D40 & D48 & D56 & D64 & D68 & D72
                  & Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & BX & BN & BC).
  destruct HR as (KX & KN & KC & _).
  split; [exact ID0|].
  split; [| split; [exact (obuf_exitA m m' HA _ _ _ hx OX PX WM KX BX)|
                    split; [exact (obuf_exitA m m' HA _ _ _ hn ON PN WM KN BN)
                           | exact (obuf_exitA m m' HA _ _ _ hc OCm PC WM KC BC)]]].
  exists H. split; [exact EH|].
  unfold ZtRepA.gzh_cellsA. split; [exact S0|]. split; [exact S8|]. split; [exact S256|].
  exists (InflHdSA.optrA hx (gzh_extra g')), (InflHdSA.optrA hn (gzh_name g')), (InflHdSA.optrA hc (gzh_comment g')).
  split; [exact (obuf_ptr_bkA HA _ _ _ hx PX KX)|].
  split; [exact (obuf_ptr_bkA HA _ _ _ hn PN KN)|].
  split; [exact (obuf_ptr_bkA HA _ _ _ hc PC KC)|].
  split; [exact (cell_rw4A m m' _ _ _ C0 WM D0)|]. split; [exact (cell_rw8A m m' _ _ _ C8 WM D8)|].
  split; [exact (cell_rw4A m m' _ _ _ C16 WM D16)|]. split; [exact (cell_rw4A m m' _ _ _ C20 WM D20)|].
  split; [exact (cell_rw8A m m' _ _ _ C24 WM D24)|]. split; [exact (cell_rw4A m m' _ _ _ C32 WM D32)|].
  split; [exact (cell_rw4A m m' _ _ _ C36 WM D36)|]. split; [exact (cell_rw8A m m' _ _ _ C40 WM D40)|].
  split; [exact (cell_rw4A m m' _ _ _ C48 WM D48)|]. split; [exact (cell_rw8A m m' _ _ _ C56 WM D56)|].
  split; [exact (cell_rw4A m m' _ _ _ C64 WM D64)|]. split; [exact (cell_rw4A m m' _ _ _ C68 WM D68)|].
  split; [exact (cell_rw4A m m' _ _ _ C72 WM D72)|].
  split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|]. split; [exact Q5|].
  split; [exact Q6|]. split; [exact Q7|]. split; [exact Q8|]. split; [exact Q9| exact Q10].
Qed.
