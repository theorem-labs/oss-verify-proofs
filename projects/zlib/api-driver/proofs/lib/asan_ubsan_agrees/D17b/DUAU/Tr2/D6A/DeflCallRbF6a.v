(*            (shared C5               , rules                ):                                  ,                 11-15 text                               (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                         (Both/D6A, NEW; OLD: no text;            YES       ; owner row s2b       ): the read_buf
   CALL at an lz strategy frame on the dsl BOTH image, at the DI level of the strategies kit (DeflKit6a.DI,
   DeflKitA6a.AF6a, DeflKitF6a.DKF), from the memory-level contract ReadBufB6a.read_buf_run6aF (r5 ef1f3221) and the
   checksum tables' footprint CkStmtF6a.ck_tabs_rngF, as the ASan texts premised adler32 / crc32. The shape is
   D6U/ReadBuf6u's call_rbw / call_rbo:
   - [call_rbw6aF]: read_buf(strm, window + off, size): DI of the model's read_buf X (RB_window off) size.
   - [call_rbo6aF]: read_buf(strm, next_out, size): DI, on read_buf's own memory as the base, of the state with the
     input side moved ([rbx_cs6a]) and the bytes at next_out; the caller's tail moves next_out / avail_out /
     total_out (DeflAwF6a.emit_finish, as the ASan DStA6a_A did after its inline copy).
   Both stand on [rb_call6aF]: up to read_buf's stack window, the contract's memory is the tower of five stores
   [rb_tower6a] (the bytes, then next_in, avail_in, total_in, adler), by [rdn_pt_rb] / [agree_peel_rb]. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM TrSmallModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface ZChkAdl AdlerModel DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import DS6 DeflSlow6_1_free DeflSlow6_4_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem Arr Step Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflBlkApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKit6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflStWinF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ReadBufK6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ReadBufB6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CkStmtF6a.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* ------------------------------------------------------------------ *)
(* a read that returned bytes, against a write of the same bytes        *)
(* ------------------------------------------------------------------ *)

(* where M is mapped, a read of bs at a gives back bs's bytes: M agrees there with any memory that wrote bs at a *)
Lemma rdn_pt_rb : forall segs bs (M m : word -> option byte) (a : Z) (x : word),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn segs M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a) (length bs) = Some bs -> 0 <= a -> a + Z.of_nat (length bs) <= 2 ^ 64 ->
  a <= bv_unsigned x < a + Z.of_nat (length bs) -> M x <> None -> M x = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a) bs x.
Proof using.   (* pin (           ): Rocq's Suggest Proof Using for the pristine port (c25) *)
  intros segs bs. induction bs as [|b bs IH]; intros M m a x Hr H0 H1 Hx HM; cbn [length] in *;
    rewrite ?Nat2Z.inj_succ in *; [lia|].
  cbn [wbytes]. cbn [rdn] in Hr.
  replace (zw a + 1)%bv with (zw (a + 1)) in * by (unfold zw; symmetry; apply Mem.wa_succ).
  destruct (Z.eq_dec (bv_unsigned x) a) as [E|E].
  - assert (Ex : x = zw a) by (apply bv_eq; rewrite u_zw_small by lia; exact E). subst x.
    rewrite (wbytes_inside _ (a + 1) bs (zw a)) by (try rewrite u_zw_small by lia; lia).
    cbv beta. unfold bv_eqb. rewrite Z.eqb_refl.
    revert Hr. destruct (M (zw a)) as [c|] eqn:EM; [|exfalso; exact (HM eq_refl)].
    destruct (rdn segs M (zw (a + 1)) (length bs)) as [rest|]; [|discriminate].
    intros Hr. injection Hr as Ec Erest. subst c. reflexivity.
  - revert Hr.
    destruct (match M (zw a) with Some b0 => Some b0 | None => seg_rom segs (zw a) end) as [c|]; [|discriminate].
    destruct (rdn segs M (zw (a + 1)) (length bs)) as [rest|] eqn:Er; [|discriminate].
    intros Hr. injection Hr as Ec Erest. subst c rest.
    apply (IH M _ (a + 1) x Er); [lia | lia | lia | exact HM].
Qed.

(* peel one written range off an agreement: outside the rest, M agrees with the memory that wrote bs at a *)
Lemma agree_peel_rb : forall segs F (m M : word -> option byte) (a kz : Z) bs,
  Z.of_nat (length bs) = kz -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out ((a, kz) :: F) m M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn segs M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a) (length bs) = Some bs ->
  0 <= a -> a + kz <= 2 ^ 64 ->
  (forall x : word, a <= bv_unsigned x < a + kz -> M x <> None) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a) bs) M.
Proof using.   (* pin (           ): Rocq's Suggest Proof Using for the pristine port (c25) *)
  intros segs F m M a kz bs Hl Hag Hr H0 H1 HM x Hx. subst kz.
  destruct (Z_lt_dec (bv_unsigned x) a) as [L|L];
    [|destruct (Z_lt_dec (bv_unsigned x) (a + Z.of_nat (length bs))) as [L2|L2]].
  - rewrite wbytes_inside by lia. apply Hag. cbn [in_franges]. intros [Hin|Hin]; [lia | exact (Hx Hin)].
  - apply (rdn_pt_rb segs bs M m a x Hr H0 H1 ltac:(lia) (HM x ltac:(lia))).
  - rewrite wbytes_inside by lia. apply Hag. cbn [in_franges]. intros [Hin|Hin]; [lia | exact (Hx Hin)].
Qed.

Lemma agree_out_wbytes_rb : forall F (m m' : word -> option byte) (a : word) bs,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out F m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m a bs) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m' a bs).
Proof using.   (* pin (           ): Rocq's Suggest Proof Using for the pristine port (c25) *)
  intros F m m' a bs H x Hx. revert m m' a H. induction bs as [|b bs IH]; intros m m' a H; cbn [wbytes]; [exact (H x Hx)|].
  apply IH. intros y Hy. cbv beta. destruct (bv_eqb y a); [reflexivity | exact (H y Hy)].
Qed.

(* ------------------------------------------------------------------ *)
(* the model's read_buf                                                 *)
(* ------------------------------------------------------------------ *)

Definition rb_n6a (X : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state) (size : Z) : Z := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufB6a.rb_len6a (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X)) size.

Lemma rb_len_eq6a : forall X size,
  (if size <? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X) then size else OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X)) = rb_n6a X size.
Proof using.   (* pin (           ): Rocq's Suggest Proof Using for the pristine port (c25) *)
  intros X size. unfold rb_n6a, ReadBufB6a.rb_len6a.
  destruct (Z.ltb_spec size (cs_avail_in (ds_strm X))), (Z.ltb_spec (cs_avail_in (ds_strm X)) size); lia.
Qed.

(* the stream read_buf leaves, as the model writes it (U: ReadBuf6u.rb_io / rbx_cs; ASan: DStA6a_A.rbx_csA) *)
Definition rb_io6a (st : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cstrm) (len : Z) : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cstrm :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cset_total_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cset_next_in st (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_next_in st + len)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_total_in st + len)).

Definition rbx_cs6a (st : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cstrm) (wrap n : Z) : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cstrm :=
  let bytes := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_slice (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_input st) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_next_in st) n in
  let st1 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cset_avail_in st (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_in st - n) in
  rb_io6a (if wrap =? 1 then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cset_adler st1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.adler32_upd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_adler st1) bytes)
           else if wrap =? 2 then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cset_adler st1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.crc32_upd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_adler st1) bytes) else st1) n.

(* the checksum read_buf stores, and the stream in the tower's order *)
Definition rb_adl6a (st : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cstrm) (wrap n : Z) : Z :=
  let bytes := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_slice (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_input st) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_next_in st) n in
  if wrap =? 1 then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.adler32_upd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_adler st) bytes
  else if wrap =? 2 then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.crc32_upd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_adler st) bytes else OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_adler st.

Definition rb_st4 (st : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cstrm) (wrap n : Z) : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cstrm :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cset_adler (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cset_total_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cset_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cset_next_in st (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_next_in st + n)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_in st - n))
                            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_total_in st + n)))
             (rb_adl6a st wrap n).

Lemma rb_st4_eq : forall st wrap n, rb_st4 st wrap n = rbx_cs6a st wrap n.
Proof using.   (* pin (           ): Rocq's Suggest Proof Using for the pristine port (c25) *)
  intros st wrap n. unfold rb_st4, rbx_cs6a, rb_adl6a, rb_io6a. cbv zeta.
  destruct (wrap =? 1); [|destruct (wrap =? 2)]; destruct st; reflexivity.
Qed.

Lemma ss_ss6a : forall X a b, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_strm (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_strm X a) b = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_strm X b.
Proof using. intros [] a b. reflexivity. Qed.

Lemma read_buf_win6a : forall X off size, 0 < rb_n6a X size ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.read_buf X (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.RB_window off) size =
  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_strm (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_window X (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_upd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_window X) off
                             (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_slice (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_input (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_next_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X)) (rb_n6a X size))))
            (rbx_cs6a (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_wrap X) (rb_n6a X size)),
   rb_n6a X size).
Proof using.   (* pin (           ): Rocq's Suggest Proof Using for the pristine port (c25) *)
  intros X off size Hn. unfold read_buf. cbv zeta. rewrite rb_len_eq6a.
  replace (rb_n6a X size =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  unfold rbx_cs6a, rb_io6a. cbv zeta. reflexivity.
Qed.

Lemma read_buf_zero6a : forall X dst size, rb_n6a X size = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.read_buf X dst size = (X, 0).
Proof using.   (* pin (           ): Rocq's Suggest Proof Using for the pristine port (c25) *)
  intros X dst size Hn. unfold read_buf. cbv zeta. rewrite rb_len_eq6a, Hn. reflexivity.
Qed.

Section KitRb.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.ds_ptrs) (zp : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zs_ptrs) (ds : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state) (flush : Z) (ra : word)
          (sp K FR : Z) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint).
Local Abbreviation W := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_window p).
Local Abbreviation PV := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_prev p).
Local Abbreviation HD := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_head p).
Local Abbreviation PB := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_pending_buf p).
Local Abbreviation strm := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_strm p).
Local Abbreviation INP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zp_in zp).
Local Abbreviation OUTB := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zp_out zp).
Local Abbreviation ws := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_size ds).
Local Abbreviation hs := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_hash_size ds).
Local Abbreviation lbs := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lit_bufsize ds).
Local Abbreviation PBL := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lit_bufsize ds * 4).
Local Abbreviation ILEN := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_input (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm ds))).
Local Abbreviation OLEN0 := (Z.of_nat (length (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_out_rev (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm ds)))).
Local Abbreviation AV0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm ds)).
Local Abbreviation STK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_STK6A.
Hypothesis HA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitA6a.DKHA ROM mem S p zp ds flush ra sp K FR.
Let HH : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DKH ROM mem S p zp ds flush ra sp K FR := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitA6a.dka_h _ _ _ _ _ _ _ _ _ _ _ HA.
Let HL : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflBlkApi6a.ZRH6a K mem S sp p zp ds := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.DWF ds := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.
Local Abbreviation DI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI ROM mem S p zp ds sp K FR).
Local Abbreviation AF := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitA6a.AF6a S p zp ds sp K FR).
Local Abbreviation GDo := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.GDo S p zp ds sp K FR).

Local Ltac apartF i j H :=
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.apart, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflBlkApi6_free.zr_regions in H; cbn [nth fst snd] in H; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DS6.ds6_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zsl_SIZE in H.
Local Ltac mappedF i H :=
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.mapped_i _ _ _ _ _ _ _ _ _ _ _ HH i ltac:(lia)) as H; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflBlkApi6_free.ZRF in H; cbn [nth fst snd] in H;
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DS6.ds6_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zsl_SIZE in H.

Hypothesis HF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitF6a.DKF RNG K S sp p zp ds.
Hypothesis RBR : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufB6a.read_buf_run6aF.
Hypothesis HTABF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CkStmtF6a.ck_tabs_rngF RNG.

(* a range inside the kit's regions is apart from the image *)
Lemma zrf_img_apart6a : forall a n, 0 < n -> (forall x, a <= x < a + n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflBlkApi6_free.ZRF K S sp p zp ds) x) ->
  a + n <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_LO \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_HI <= a.
Proof using HL.   (* pin (           ): Rocq's Suggest Proof Using for the pristine port (c25) *)
  intros a n Hn Hin.
  destruct (Z_le_gt_dec (a + n) IMG6A_LO) as [H|H]; [left; exact H|]. right.
  destruct (Z_le_gt_dec IMG6A_HI a) as [H2|H2]; [exact H2|]. exfalso.
  assert (Hlh : IMG6A_LO < IMG6A_HI) by (unfold IMG6A_LO, IMG6A_HI; lia).
  apply (zrh_img _ _ _ _ _ _ _ HL (Z.max a IMG6A_LO)); [apply Hin; lia | lia].
Qed.

(* DI does not depend on its base but through the agreement: any DI memory is its own base *)
Lemma DI_self6a : forall m1 M X, DI m1 M X -> DI M M X.
Proof using.   (* pin (           ): Rocq's Suggest Proof Using for the pristine port (c25) *)
  intros m1 M X (HB & HR & HS3). split; [exact HB|]. split; [|exact HS3].
  destruct HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  exact (conj Cw (conj Cp (conj Ch (conj Zs (conj Zi (conj Zo (conj (conj HRC (conj HRD (conj (agree_out_refl _ _) (conj MF HGR)))) HC))))))).
Qed.

(* the buffer read_buf writes: inside one region of the kit, apart from the rest *)
Definition BUFOK (m : word -> option byte) (buf n : Z) : Prop :=
  1 <= buf /\ buf + n <= 2 ^ 47
  /\ (buf + n <= INP \/ INP + ILEN <= buf) /\ (buf + n <= strm \/ strm + 112 <= buf)
  /\ (buf + n <= S \/ S + 5968 <= buf) /\ (buf + n <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_LO \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_HI <= buf)
  /\ (buf + n <= sp - K \/ sp <= buf)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped m buf n /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m buf n /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m buf n /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng buf n
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG buf n /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng RNG buf n.

(* the contract's memory, up to the stack window: the bytes at buf, then next_in, avail_in, total_in, adler *)
Definition rb_tower6a (m : word -> option byte) (X : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state) (buf : Z) (bs : list byte) (n : Z)
  : word -> option byte :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw buf) bs)
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (strm + 0)) (Z_to_le_bytes 8 (INP + (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_next_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X) + n))))
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (strm + 8)) (Z_to_le_bytes 4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X) - n)))
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (strm + 16)) (Z_to_le_bytes 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_total_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X) + n))))
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (strm + 96)) (Z_to_le_bytes 8 (rb_adl6a (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_wrap X) n)).

(* lia splits every disjunction in sight: the arithmetic below runs with none in the context, and a disjunctive fact
   is brought in only where a goal needs it, already split (rbd) *)
Local Ltac clear_disj := repeat match goal with H : _ \/ _ |- _ => clear H end.
Local Ltac rbl :=
  clear_disj;
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_STK6A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_FR6A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufB6a.RB_ZS6A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zsl_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DS6.ds6_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_HI in *; lia.
Local Ltac rbd H := destruct H as [H|H]; first [left; rbl | right; rbl | rbl].
(* speed (    ;          ): rbl's idea for a goal that needs ONE disjunctive fact H0: clear every other disjunction *)
Local Ltac clear_disj_but H0 := repeat match goal with H : _ \/ _ |- _ => lazymatch H with H0 => fail | _ => clear H end end.

(** * the contract at the kit's level: up to read_buf's stack window, the memory is the five stores' tower *)
Lemma rb_call6aF : forall regs m1 m X (buf size : Z) (ra' : word) (spc : Z),
  DI m1 m X -> AF m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Hoare.ret_ok ra' ->
  0 <= size < 2 ^ 31 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X) < 2 ^ 32 ->
  0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_next_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_next_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X) + rb_n6a X size <= ILEN ->
  0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_wrap X < 2 ^ 31 -> (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_wrap X = 1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.AdlerModel.adler_canon (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_adler (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X))) ->
  0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_adler (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X) < 2 ^ 64 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_total_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X) < 2 ^ 64 ->
  (forall j, 0 <= j < ILEN -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_input (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm ds)) j < 256) ->
  sp - K + STK <= spc <= sp - FR ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 1 = ra' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw spc -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw strm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw buf ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw size ->
  (0 < rb_n6a X size -> BUFOK m buf (rb_n6a X size)) ->
  let n := rb_n6a X size in
  let bs := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.fbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_input (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm ds))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_next_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X)) (Z.to_nat n) in
  exists R M,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_read_buf) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ra' M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw n /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw spc
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufB6a.RB_CLOB6A = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r)
    /\ (n = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(spc - STK, STK)] m M)
    /\ (0 < n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(spc - STK, STK)] (rb_tower6a m X buf bs n) M
                 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(buf, n); (strm, 112)] m (rb_tower6a m X buf bs n))
    /\ (forall x, m x <> None -> M x <> None).
Proof using HF HL HTABF RBR.   (* pin (           ): Rocq's Suggest Proof Using for the pristine port (c25) *)
  intros regs m1 m X buf size ra' spc HDI HAF Hret Hsz Hai Hni Hnl Hw Hcan Had Hti Hib Hspc P1 P2 P10 P11 P12 HBUF n bs.
  assert (En : n = rb_n6a X size) by reflexivity.
  pose proof HDI as (HB & HR & (Ews & Ehs & Elbs)).
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & HM & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof HM as (HRC & HRD & HAG & MF & HGR).
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI. unfold HIGHMEM_LO in HHI.
  pose proof HAF as (RTC & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & TB & HI & WW & WPB & WOUT & WIN).
  pose proof (proj2 (dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH) m HRD) as HMI.
  pose proof (dkf_open _ _ _ _ _ _ _ HF)
    as (FI & FK & FS & FW & FPV & FHD & FPB & FZ & FO & FSw & FWw & FPVw & FHDw & FPBw & FZw & FOw & FIN & FINw).
  pose proof (UBT_d _ _ _ _ _ _ _ _ _ _ _ HH) as U.
  pose proof (ubt_S1 _ _ U) as US1. pose proof (ubt_S8 _ _ U) as US8.
  pose proof (ubt_strm1 _ _ U) as UT1. pose proof (ubt_strm8 _ _ U) as UT8. clear U.
  mappedF 6%nat M6.
  pose proof (zsl_next_in s6a_segs _ _ _ _ _ Zs) as C0. pose proof (zsl_avail_in s6a_segs _ _ _ _ _ Zs) as C8.
  pose proof (zsl_total_in s6a_segs _ _ _ _ _ Zs) as C16. pose proof (zsl_state s6a_segs _ _ _ _ _ Zs) as C56.
  pose proof (zsl_adler s6a_segs _ _ _ _ _ Zs) as C96. pose proof (ds6a_wrap _ _ _ _ Hsc) as CW.
  rewrite Z.add_0_r in C0.
  unfold zsl_input in Zi. rewrite Ein in Zi.
  assert (Hn0 : 0 <= n <= size /\ n <= cs_avail_in (ds_strm X)).
  { rewrite En. unfold rb_n6a, ReadBufB6a.rb_len6a. destruct (Z.ltb_spec (cs_avail_in (ds_strm X)) size); lia. }
  assert (Lbs : length bs = Z.to_nat n) by (unfold bs; apply fbytes_length).
  assert (Ln : Z.of_nat (length bs) = n) by (rewrite Lbs; lia).
  assert (HSW : stk_shz0 s6a_segs m spc STK).
  { unfold stk_shz0 in *. eapply shz0_sub; [exact H8 | rbl | rbl | rbl | rbl]. }
  (* the bytes moved, when there are some: the contract's premise, then its footprint *)
  assert (HPOS : 0 < n ->
     (rdn s6a_segs m (zw (INP + cs_next_in (ds_strm X))) (length bs) = Some bs
      /\ 1 <= INP + cs_next_in (ds_strm X) /\ INP + cs_next_in (ds_strm X) + n < 2 ^ 64
      /\ 1 <= buf /\ buf + n < 2 ^ 64
      /\ (buf + n <= INP + cs_next_in (ds_strm X) \/ INP + cs_next_in (ds_strm X) + n <= buf)
      /\ (buf + n <= strm \/ strm + ReadBufB6a.RB_ZS6A <= buf)
      /\ (INP + cs_next_in (ds_strm X) + n <= strm \/ strm + ReadBufB6a.RB_ZS6A <= INP + cs_next_in (ds_strm X))
      /\ (buf + n <= S + 48 \/ S + 52 <= buf)
      /\ (buf + n <= A_SHGOT \/ A_SHGOT + 8 <= buf)
      /\ (buf + n <= A_SHVAR \/ A_SHVAR + 8 <= buf)
      /\ (buf + n <= spc - STK \/ spc <= buf)
      /\ (INP + cs_next_in (ds_strm X) + n <= spc - STK \/ spc <= INP + cs_next_in (ds_strm X))
      /\ mapped m buf n
      /\ shz s6a_segs m (INP + cs_next_in (ds_strm X)) n /\ shz s6a_segs m buf n
      /\ asan_win m (INP + cs_next_in (ds_strm X)) n /\ asan_win m buf n /\ amem_rng buf n)
     /\ (rng RNG (INP + cs_next_in (ds_strm X)) n /\ rng RNG buf n
         /\ win_shad_rng RNG (INP + cs_next_in (ds_strm X)) n /\ win_shad_rng RNG buf n)).
  { intros Hpos. rewrite En in Hpos. specialize (HBUF Hpos). rewrite <- En in HBUF, Hpos.
    destruct HBUF as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11 & B12 & B13).
    assert (IL0 : 0 < ILEN) by rbl.
    assert (HIP : 0 < INP) by (destruct (zrh_I _ _ _ _ _ _ _ HL) as [HI0|HI0]; [exact HI0 | rbl]).
    specialize (WIN IL0). specialize (FIN IL0). specialize (FINw IL0).
    split.
    - split; [rewrite Lbs; unfold bs; apply (cells_rdn s6a_segs m INP ILEN); [exact Zi | rbl | rbl | rbl | rbl]|].
      split; [rbl|]. split; [rbl|]. split; [rbl|]. split; [rbl|].
      split; [rbd B3|].
      split; [rbd B4|].
      split; [apartF 6%nat 8%nat A68; rbd A68|].
      split; [rbd B5|].
      split; [unfold A_SHGOT; rbd B6|].
      split; [unfold A_SHVAR; rbd B6|].
      split; [rbd B7|].
      split; [apartF 0%nat 8%nat A08; rbd A08|].
      split; [exact B8|]. split; [apply HI; rbl|]. split; [exact B9|].
      split; [apply (asan_win_rwin m INP ILEN); [exact WIN | rbl | rbl | rbl | rbl]|]. split; [exact B10 | exact B11].
    - split; [eapply rng_sub; [exact FIN | rbl | rbl]|]. split; [exact B12|].
      split; [eapply wsr_subK; [exact FINw | rbl | rbl | rbl] | exact B13]. }
  (* speed (    ;          ): read_buf's contract applied in steps, its premises a few per sentence (the one destruct of
     the whole application took 16.3 s u); the same terms, in the same order *)
  pose proof (RBR RNG m regs strm buf size (INP + cs_next_in (ds_strm X)) (cs_avail_in (ds_strm X))
              (cs_total_in (ds_strm X)) (cs_adler (ds_strm X)) S (ds_wrap X) bs spc ra') as HRB.
  specialize (HRB ltac:(rbl) UT8 ltac:(rbl) C0 C8 C16 C56 C96).
  specialize (HRB ltac:(rbl) US8 ltac:(rbl) CW).
  specialize (HRB ltac:(apartF 1%nat 6%nat A16;
                       first [ (clear - A16; destruct A16 as [A16|A16]; [left; rbl | right; rbl]) | rbd A16 ])).
  specialize (HRB ltac:(first [ (clear - HIN Hni Hnl Hn0 En; rbl) | rbl ]) Hai Hsz Hti Had Hw Hcan).   (* speed (         ): 0 <= INP + next_in < 2 ^ 64 from its own facts (      c31) *)
  specialize (HRB ltac:(rewrite Ln, En; reflexivity) ltac:(intros Hp; exact (proj1 (HPOS Hp)))).
  specialize (HRB ltac:(apartF 0%nat 6%nat A06;
                       first [ (clear - A06 Hspc HFK HKF; destruct A06 as [A06|A06]; [right; rbl | left; rbl]) | rbd A06 ])).
  specialize (HRB ltac:(apartF 0%nat 1%nat A01;
                       first [ (clear - A01 Hspc HFK HKF; destruct A01 as [A01|A01]; [right; rbl | left; rbl]) | rbd A01 ])).
  specialize (HRB ltac:(eapply shz0_sub; [exact H6 | rbl | rbl | rbl | rbl])).
  specialize (HRB ltac:(eapply shz0_sub; [exact H1 | rbl | rbl | rbl | rbl])).
  specialize (HRB ltac:(pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (_ & _ & _ & _ & _ & _ & A6 & _);
                    unfold amem_rng, SHB, HIGHMEM_LO in A6 |- *; rbd A6)).
  specialize (HRB ltac:(pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (_ & A1 & _);
                    unfold amem_rng, SHB, HIGHMEM_LO in A1 |- *; rbd A1)).
  specialize (HRB ltac:(intros x Hx; apply HGR; apply M6; rbl)).
  specialize (HRB ltac:(assert (Hs : strm + 112 <= IMG6A_LO \/ IMG6A_HI <= strm)
                      by (apply zrf_img_apart6a; [rbl | intros x Hx; unfold ZRF; cbn [in_franges]; do 6 right; left; rbl]);
                    rbd Hs)).
  specialize (HRB ltac:(assert (Hs : strm + 112 <= IMG6A_LO \/ IMG6A_HI <= strm)
                      by (apply zrf_img_apart6a; [rbl | intros x Hx; unfold ZRF; cbn [in_franges]; do 6 right; left; rbl]);
                    rbd Hs)).
  specialize (HRB RTC (proj1 RTC) TB HMI ltac:(rbl)).
  specialize (HRB ltac:(rbl) HSW).
  specialize (HRB ltac:(intros x Hx; apply MF; first [ (clear - Hx Hspc HFK HKF; rbl) | rbl ]) Hret P1 P2 P10 P11 P12 FI).
  specialize (HRB ltac:(eapply rng_sub; [exact FK | rbl | rbl]) ltac:(eapply rng_sub; [exact FZ | rbl | rbl])).
  specialize (HRB ltac:(apply wsr_shzK; [rbl | rbl | eapply wsr_subK; [exact FZw | rbl | rbl | rbl]])).
  specialize (HRB ltac:(eapply rng_sub; [exact FS | rbl | rbl])).
  specialize (HRB ltac:(apply wsr_shzK; [rbl | rbl | eapply wsr_subK; [exact FSw | rbl | rbl | rbl]])).
  specialize (HRB ltac:(intros Hp; exact (proj2 (HPOS Hp))) HTABF).
  destruct HRB as (R & M & Hms & R10 & R2 & Hfr & H0 & Hpos & HG' & HMI' & HSK').
  replace (zw ReadBufB6a.A6A_READ_BUF) with ((waddr! AddrAU.f_read_buf) : word) in Hms by (apply bv_eq; reflexivity).
  change (ReadBufB6a.rb_len6a (cs_avail_in (ds_strm X)) size) with n in R10, H0, Hpos.
  exists R, M. split; [exact Hms|]. split; [exact R10|]. split; [exact R2|]. split; [exact Hfr|].
  split.
  { intros N0. apply (stk_out_tighten _ _ spc STK (H0 N0) HSW HSK').
    (* speed (         ): its 3 arithmetic premises one per sentence *)
    rbl. rbl. rbl. }
  split; [| exact HG'].
  intros Npos.
  destruct (HPOS Npos) as ((_ & _ & _ & Q3 & _ & _ & _ & _ & _ & _ & _ & _ & _ & Q13 & _ & _ & _ & _ & Q18) & _).
  destruct (Hpos Npos) as (Rb & Cni & Cav & Ctot & Cadl & Hag).
  (* the tower against m: only the bytes and the stream move *)
  assert (AGT : agree_out [(buf, n); (strm, 112)] m (rb_tower6a m X buf bs n)).
  { unfold rb_tower6a.
    do 4 (apply agree_out_wbytes; [ | rbl | rewrite length_Z_to_le_bytes; cbn; rbl
                                    | apply sub_franges_later; apply sub_franges_here; rewrite ?length_Z_to_le_bytes; cbn; rbl]).
    apply agree_out_wbytes; [apply agree_out_refl | rbl | rewrite Ln; rbl | apply sub_franges_here; rewrite ?Ln; rbl]. }
  split; [| exact AGT].
  (* the five stores peeled off the contract's agreement *)
  assert (Hag5 : agree_out ((buf, n) :: (strm + 0, 8) :: (strm + 8, 4) :: (strm + 16, 8) :: (strm + 96, 8)
                            :: stk_out spc STK) m M).
  { eapply agree_out_weaken; [exact Hag|]. intros x Hx. unfold stk_out in *. cbn [in_franges] in Hx |- *.
    first [ (clear - Hx; lia) | (clear_disj_but Hx; lia) | lia ]. }   (* speed (         ): only Hx's disjunction in sight *)
  assert (HMg : forall x : word, in_franges [(buf, n); (strm, 112)] (bv_unsigned x) -> M x <> None).
  { intros x [Hx|[Hx|[]]]; apply HG'; [apply Q13; lia | apply HGR; apply M6; lia]. }
  pose proof (agree_peel_rb s6a_segs _ m M buf n bs Ln Hag5 Rb ltac:(rbl) ltac:(rbl)
                ltac:(intros x Hx; apply HMg; cbn [in_franges]; lia)) as T1.
  pose proof (agree_peel_rb s6a_segs _ _ M (strm + 0) 8 (Z_to_le_bytes 8 (INP + (cs_next_in (ds_strm X) + n)))
                ltac:(rewrite length_Z_to_le_bytes; reflexivity) T1
                ltac:(rewrite length_Z_to_le_bytes, Z.add_0_r, Z.add_assoc; exact Cni) ltac:(rbl) ltac:(rbl)
                ltac:(intros x Hx; apply HMg; cbn [in_franges]; lia)) as T2.
  pose proof (agree_peel_rb s6a_segs _ _ M (strm + 8) 4 (Z_to_le_bytes 4 (cs_avail_in (ds_strm X) - n))
                ltac:(rewrite length_Z_to_le_bytes; reflexivity) T2
                ltac:(rewrite length_Z_to_le_bytes; exact Cav) ltac:(rbl) ltac:(rbl)
                ltac:(intros x Hx; apply HMg; cbn [in_franges]; lia)) as T3.
  pose proof (agree_peel_rb s6a_segs _ _ M (strm + 16) 8 (Z_to_le_bytes 8 (wrap64 (cs_total_in (ds_strm X) + n)))
                ltac:(rewrite length_Z_to_le_bytes; reflexivity) T3
                ltac:(rewrite length_Z_to_le_bytes, wrap64_mod; exact Ctot) ltac:(rbl) ltac:(rbl)
                ltac:(intros x Hx; apply HMg; cbn [in_franges]; lia)) as T4.
  assert (Eadl : ReadBufB6a.rb_adler6a (ds_wrap X) (cs_adler (ds_strm X)) buf bs = rb_adl6a (ds_strm X) (ds_wrap X) n).
  { assert (EbZ : bZ bs = arr_slice (cs_input (ds_strm X)) (cs_next_in (ds_strm X)) n).
    { unfold bs, arr_slice. rewrite Ein. apply bZ_fbytes_slice. intros i Hi. apply Hib.
      first [ (clear - Hi Hni Hnl En Hn0; rbl) | rbl ]. }   (* speed (         ): the bound's own facts only *)
    unfold ReadBufB6a.rb_adler6a, rb_adl6a. cbv zeta.
    destruct (Z.eqb_spec (ds_wrap X) 1) as [W1|W1].
    - rewrite (adler32_z_spec_canon _ _ bs (Hcan W1)) by rbl. unfold adler32_upd. rewrite EbZ. reflexivity.
    - destruct (Z.eqb_spec (ds_wrap X) 2) as [W2|W2]; [|reflexivity].
      change (map (fun b : byte => bv_unsigned b) bs) with (bZ bs). rewrite EbZ. reflexivity. }
  pose proof (agree_peel_rb s6a_segs _ _ M (strm + 96) 8 (Z_to_le_bytes 8 (rb_adl6a (ds_strm X) (ds_wrap X) n))
                ltac:(rewrite length_Z_to_le_bytes; reflexivity) T4
                ltac:(rewrite length_Z_to_le_bytes, <- Eadl; exact Cadl) ltac:(rbl) ltac:(rbl)
                ltac:(intros x Hx; apply HMg; cbn [in_franges]; lia)) as T5.
  assert (HSWt : stk_shz0 s6a_segs (rb_tower6a m X buf bs n) spc STK).
  { unfold stk_shz0 in *. eapply shz0_agree; [exact AGT | | exact HSW].
    apply nogap_apart_shadow.
    2: rbl. 2: rbl. 2: rbl.   (* speed (         ): the 3 side goals one per sentence *)
    intros x [Hx|[Hx|[]]].
    - unfold amem_rng, SHB, HIGHMEM_LO in Q18 |- *. first [ (clear - Q18 Hx; lia) | (clear_disj_but Q18; lia) | lia ].
    - pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (_ & _ & _ & _ & _ & _ & A6 & _).
      unfold amem_rng, SHB, HIGHMEM_LO, zsl_SIZE in A6 |- *. first [ (clear - A6 Hx; lia) | (clear_disj_but A6; lia) | lia ]. }
  apply (stk_out_tighten _ _ spc STK T5 HSWt HSK').
  rbl. rbl. rbl.   (* speed (         ): its 3 arithmetic premises one per sentence *)
Qed.


(* the model's window after the copy, byte by byte (DStA6a_L.upd_slice_getA's proof, under this text's name) *)
Lemma upd_slice_get_rb : forall (w a : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr) off src n i, 0 <= n -> 0 <= i < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len w ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_upd w off (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_slice a src n)) i = if (off <=? i) && (i <? off + n) then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get a (src + (i - off)) else OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get w i.
Proof using.   (* pin (           ): Rocq's Suggest Proof Using for the pristine port (c25) *)
  intros w a off src n i Hn Hi. rewrite (arr_get_upd _ _ _ _ 0). rewrite arr_slice_length. unfold arr_inb.
  destruct (Z.leb_spec off i), (Z.ltb_spec i (off + Z.max 0 n)), (Z.ltb_spec i (off + n)), (Z.leb_spec 0 i), (Z.ltb_spec i (arr_len w));
    cbn [andb]; try reflexivity; try lia.
  unfold arr_slice. rewrite arr_slice_nat_nth by lia. f_equal; lia.
Qed.

(* the four stream stores of the tower, at the DI level, on any base *)
Lemma rb_strm_DI : forall m0 M0 Y n,
  DI m0 M0 Y -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_next_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm Y) -> 0 <= n ->
  DI m0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M0
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (strm + 0)) (Z_to_le_bytes 8 (INP + (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_next_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm Y) + n))))
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (strm + 8)) (Z_to_le_bytes 4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm Y) - n)))
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (strm + 16)) (Z_to_le_bytes 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_total_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm Y) + n))))
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (strm + 96)) (Z_to_le_bytes 8 (rb_adl6a (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm Y) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_wrap Y) n)))
     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_strm Y (rbx_cs6a (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm Y) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_wrap Y) n)).
Proof using HH.   (* pin (           ): Rocq's Suggest Proof Using for the pristine port (c25) *)
  intros m0 M0 Y n HDI Hni Hn.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof HDI as (_ & (_ & _ & _ & Zs & _ & _ & _ & HC) & _). pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (DI_st_strm _ _ _ _ _ _ _ _ _ _ _ HH m0 M0 Y (cset_next_in (ds_strm Y) (cs_next_in (ds_strm Y) + n)) 0 8%nat
                (INP + (cs_next_in (ds_strm Y) + n)) HDI
                (zsl_upd_next_in s6a_segs M0 strm zp S (ds_strm Y) (cs_next_in (ds_strm Y) + n) Zs ltac:(lia)
                   ltac:(unfold zsl_SIZE; lia))
                eq_refl eq_refl ltac:(cbn; lia) ltac:(cbn; lia) ltac:(lia) ltac:(lia)) as HDI1.
  pose proof HDI1 as (_ & (_ & _ & _ & Zs1 & _) & _).
  pose proof (DI_st_strm _ _ _ _ _ _ _ _ _ _ _ HH m0 _ _
                (cset_avail_in (cset_next_in (ds_strm Y) (cs_next_in (ds_strm Y) + n)) (cs_avail_in (ds_strm Y) - n)) 8 4%nat
                (cs_avail_in (ds_strm Y) - n) HDI1
                (zsl_upd_avail_in s6a_segs _ strm zp S _ (cs_avail_in (ds_strm Y) - n) Zs1 ltac:(lia)
                   ltac:(unfold zsl_SIZE; lia))
                eq_refl eq_refl ltac:(cbn; lia) ltac:(cbn; lia) ltac:(lia) ltac:(lia)) as HDI2.
  pose proof HDI2 as (_ & (_ & _ & _ & Zs2 & _) & _).
  pose proof (DI_st_strm _ _ _ _ _ _ _ _ _ _ _ HH m0 _ _
                (cset_total_in (cset_avail_in (cset_next_in (ds_strm Y) (cs_next_in (ds_strm Y) + n)) (cs_avail_in (ds_strm Y) - n))
                   (wrap64 (cs_total_in (ds_strm Y) + n))) 16 8%nat
                (wrap64 (cs_total_in (ds_strm Y) + n)) HDI2
                (zsl_upd_total_in s6a_segs _ strm zp S _ (wrap64 (cs_total_in (ds_strm Y) + n)) Zs2 ltac:(lia)
                   ltac:(unfold zsl_SIZE; lia))
                eq_refl eq_refl ltac:(cbn; lia) ltac:(cbn; lia) ltac:(lia) ltac:(lia)) as HDI3.
  pose proof HDI3 as (_ & (_ & _ & _ & Zs3 & _) & _).
  pose proof (DI_st_strm _ _ _ _ _ _ _ _ _ _ _ HH m0 _ _ (rb_st4 (ds_strm Y) (ds_wrap Y) n) 96 8%nat
                (rb_adl6a (ds_strm Y) (ds_wrap Y) n) HDI3
                (zsl_upd_adler s6a_segs _ strm zp S _ (rb_adl6a (ds_strm Y) (ds_wrap Y) n) Zs3 ltac:(lia)
                   ltac:(unfold zsl_SIZE; lia))
                eq_refl eq_refl ltac:(cbn; lia) ltac:(cbn; lia) ltac:(lia) ltac:(lia)) as HDI4.
  eapply (DeflKit6a.DI_eqst ROM mem S p zp ds sp K FR); [exact HDI4|].
  rewrite !ss_ss6a. f_equal. apply rb_st4_eq.
Qed.

(* the three ranges read_buf moves are no shadow and no image (AF across the call) *)
Local Ltac af3 Hb Hi :=
  intros x Hx; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges] in Hx; destruct Hx as [Hx|[Hx|[Hx|[]]]];
  [ pose proof Hb as Hb'; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in Hb' |- *; clear Hi; rbd Hb'
  | pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitA6a.regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (_ & _ & _ & _ & _ & _ & A6x & _);
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zsl_SIZE in A6x |- *; rbd A6x
  | rbl ].
Local Ltac img3 Hb :=
  intros x Hx Hi; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges] in Hx; destruct Hx as [Hx|[Hx|[Hx|[]]]];
  [ pose proof Hb as Hb'; rbd Hb'
  | assert (Hs : strm + 112 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_LO \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_HI <= strm)
      by (apply zrf_img_apart6a; [rbl | intros y Hy; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflBlkApi6_free.ZRF; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges]; do 6 right; left; rbl]);
    rbd Hs
  | rbl ].

(** * read_buf(strm, window + off, size): DI of the model's read_buf into the window *)
Lemma call_rbw6aF : forall regs m1 m X (off size : Z) (ra' : word) (spc : Z),
  DI m1 m X -> AF m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Hoare.ret_ok ra' ->
  0 <= size < 2 ^ 31 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X) < 2 ^ 32 ->
  0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_next_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_next_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X) + rb_n6a X size <= ILEN ->
  0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_wrap X < 2 ^ 31 -> (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_wrap X = 1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.AdlerModel.adler_canon (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_adler (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X))) ->
  0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_adler (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X) < 2 ^ 64 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_total_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X) < 2 ^ 64 ->
  (forall j, 0 <= j < ILEN -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_input (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm ds)) j < 256) ->
  0 <= off -> off + rb_n6a X size <= 2 * ws ->
  sp - K + STK <= spc <= sp - FR ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 1 = ra' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw spc -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw strm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (W + off) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw size ->
  exists R M,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_read_buf) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ra' M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ DI m1 M (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.read_buf X (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.RB_window off) size)) /\ AF M
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.read_buf X (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.RB_window off) size)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw spc
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufB6a.RB_CLOB6A = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(spc - STK, STK); (W, 2 * ws); (strm, 112)] m M
    /\ (forall x, m x <> None -> M x <> None).
Proof using HF HL HTABF HWF RBR.   (* pin (           ): Rocq's Suggest Proof Using for the pristine port (c25) *)
  intros regs m1 m X off size ra' spc HDI HAF Hret Hsz Hai Hni Hnl Hw Hcan Had Hti Hib Hoff Hon Hspc P1 P2 P10 P11 P12.
  pose proof HDI as (HB & HR & (Ews & Ehs & Elbs)).
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & HM & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof HM as (HRC & HRD & HAG & MF & HGR).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (A0 & A1 & A2 & A3 & A4 & A5 & A6 & A7).
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI. unfold HIGHMEM_LO in HHI.
  pose proof HAF as (RTC & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & TB & HI & WW & WPB & WOUT & WIN).
  pose proof (dkf_open _ _ _ _ _ _ _ HF)
    as (FI & FK & FS & FW & FPV & FHD & FPB & FZ & FO & FSw & FWw & FPVw & FHDw & FPBw & FZw & FOw & FIN & FINw).
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  mappedF 2%nat M2. mappedF 6%nat M6.
  assert (Hn0 : 0 <= rb_n6a X size).
  { unfold rb_n6a, ReadBufB6a.rb_len6a. destruct (Z.ltb_spec (cs_avail_in (ds_strm X)) size); lia. }
  assert (HBUF : 0 < rb_n6a X size -> BUFOK m (W + off) (rb_n6a X size)).
  { intros Hp. unfold BUFOK.
    split; [rbl|].
    split; [pose proof A2 as A2'; unfold amem_rng, SHB, HIGHMEM_LO in A2'; rbd A2'|].
    split; [apartF 2%nat 8%nat A28; rbd A28|].
    split; [apartF 2%nat 6%nat A26; rbd A26|].
    split; [apartF 1%nat 2%nat A12; rbd A12|].
    split; [assert (Him : W + off + rb_n6a X size <= IMG6A_LO \/ IMG6A_HI <= W + off)
              by (apply zrf_img_apart6a; [rbl | intros x Hx; unfold ZRF; cbn [in_franges]; do 2 right; left; rbl]);
            exact Him|].
    split; [apartF 0%nat 2%nat A02; rbd A02|].
    split; [intros x Hx; apply HGR; apply M2; rbl|].
    split; [apply shz0_shz; [rbl | rbl | eapply shz0_sub; [exact H2 | rbl | rbl | rbl | rbl]]|].
    split; [apply (asan_win_rwin m W (2 * ws)); [exact WW | rbl | rbl | rbl | rbl]|].
    split; [pose proof A2 as A2'; unfold amem_rng, SHB, HIGHMEM_LO in A2' |- *; rbd A2'|].
    split; [eapply rng_sub; [exact FW | rbl | rbl] | eapply wsr_subK; [exact FWw | rbl | rbl | rbl]]. }
  destruct (rb_call6aF regs m1 m X (W + off) size ra' spc HDI HAF Hret Hsz Hai Hni Hnl Hw Hcan Had Hti Hib Hspc
              P1 P2 P10 P11 P12 HBUF)
    as (R & M & Hms & R10 & R2 & Hfr & HZ & HP & HG').
  exists R, M. split; [exact Hms|].
  destruct (Z.eq_dec (rb_n6a X size) 0) as [N0|N0].
  - (* nothing to read: only read_buf's frame moved *)
    rewrite (read_buf_zero6a X (RB_window off) size N0). cbn [fst snd].
    pose proof (HZ N0) as Hag.
    split.
    { apply (DI_agree6a ROM mem S p zp ds flush ra sp K FR HA m1 m M X _ HDI Hag);
        [intros x [Hx|[]]; rbl | intros x [Hx|[]]; apply MF; rbl | exact HG']. }
    split.
    { apply (AF_agree_gen _ _ _ _ _ _ _ _ _ _ _ HA [(spc - STK, STK)] m M HAF Hag);
        [intros x [Hx|[]]; rbl | intros x [Hx|[]]; rbl]. }
    split; [rewrite R10, N0; reflexivity|]. split; [exact R2|]. split; [exact Hfr|].
    split; [eapply agree_out_weaken; [exact Hag | intros x [Hx|[]]; cbn [in_franges]; left; exact Hx] | exact HG'].
  - assert (Npos : 0 < rb_n6a X size) by lia.
    assert (Him : W + off + rb_n6a X size <= IMG6A_LO \/ IMG6A_HI <= W + off)
      by (apply zrf_img_apart6a; [rbl | intros x Hx; unfold ZRF; cbn [in_franges]; do 2 right; left; rbl]).
    rewrite (read_buf_win6a X off size Npos). cbn [fst snd].
    destruct (HP Npos) as (Hag & AGT).
    set (n := rb_n6a X size) in *.
    set (bs := fbytes (arr_get (cs_input (ds_strm ds))) (cs_next_in (ds_strm X)) (Z.to_nat n)) in *.
    set (w' := arr_upd (ds_window X) off (arr_slice (cs_input (ds_strm X)) (cs_next_in (ds_strm X)) n)).
    (* the window's bytes, then the stream's four stores *)
    assert (HDIw : DI m1 (wbytes m (zw (W + off)) bs) (set_window X w')).
    { apply (DeflStWinF6a.DI_st_win_f ROM mem S p zp ds flush ra sp K FR HA); [exact HDI | rbl | rbl | | | ].
      - intros j Hj. apply Hib. rbl.
      - unfold w'. rewrite arr_len_upd. reflexivity.
      - intros i Hi. unfold w'. rewrite Ein, (upd_slice_get_rb (ds_window X)) by rbl. rewrite Z2Nat.id by rbl. reflexivity. }
    assert (HDIt : DI m1 (rb_tower6a m X (W + off) bs n) (set_strm (set_window X w') (rbx_cs6a (ds_strm X) (ds_wrap X) n)))
      by exact (rb_strm_DI m1 _ (set_window X w') n HDIw Hni ltac:(rbl)).
    assert (HGt : forall x, rb_tower6a m X (W + off) bs n x <> None -> M x <> None).
    { intros x Hx. destruct (in_franges_dec [(spc - STK, STK)] (bv_unsigned x)) as [Hin|Hout].
      - apply HG'. apply MF. destruct Hin as [Hin|[]]. rbl.
      - rewrite (Hag x Hout). exact Hx. }
    split.
    { apply (DI_agree6a ROM mem S p zp ds flush ra sp K FR HA m1 _ M _ _ HDIt Hag); [intros x [Hx|[]]; rbl | | exact HGt].
      intros x [Hx|[]]. unfold rb_tower6a. do 5 apply wbytes_grows. apply MF. rbl. }
    assert (AGM : agree_out [(W + off, n); (strm, 112); (spc - STK, STK)] m M).
    { intros x Hx. cbn [in_franges] in Hx. rewrite (Hag x ltac:(cbn [in_franges]; tauto)). apply AGT. cbn [in_franges]. tauto. }
    split.
    { apply (AF_agree_gen _ _ _ _ _ _ _ _ _ _ _ HA _ m M HAF AGM); [af3 A2 Him | img3 Him]. }
    split; [exact R10|]. split; [exact R2|]. split; [exact Hfr|].
    split; [| exact HG'].
    eapply agree_out_weaken; [exact AGM|]. intros x Hx. cbn [in_franges] in Hx |- *. clear Him. lia.
Qed.

(** * read_buf(strm, next_out, size): the input side moved and the bytes written at next_out, on read_buf's own
    memory as the base; the caller's tail moves next_out / avail_out / total_out (DeflAwF6a.emit_finish) *)
Lemma call_rbo6aF : forall regs m1 m X (size : Z) (ra' : word) (spc : Z),
  DI m1 m X -> AF m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Hoare.ret_ok ra' ->
  0 <= size < 2 ^ 31 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X) < 2 ^ 32 ->
  0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_next_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_next_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X) + rb_n6a X size <= ILEN ->
  0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_wrap X < 2 ^ 31 -> (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_wrap X = 1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.AdlerModel.adler_canon (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_adler (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X))) ->
  0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_adler (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X) < 2 ^ 64 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_total_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X) < 2 ^ 64 ->
  (forall j, 0 <= j < ILEN -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_input (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm ds)) j < 256) ->
  rb_n6a X size <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X) ->
  sp - K + STK <= spc <= sp - FR ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 1 = ra' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw spc -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw strm ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OUTB + Z.of_nat (length (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_out_rev (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X)))) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw size ->
  let n := rb_n6a X size in
  let olen := Z.of_nat (length (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_out_rev (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X))) in
  let bytes := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_slice (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_input (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_next_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X)) n in
  exists R M,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_read_buf) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ra' M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw n /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw spc
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufB6a.RB_CLOB6A = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r)
    /\ AF M /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(spc - STK, STK); (OUTB + olen, n); (strm, 112)] m M
    /\ (forall x, m x <> None -> M x <> None)
    /\ (n = 0 -> DI m1 M X)
    /\ (0 < n ->
          DI M M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_strm X (rbx_cs6a (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_wrap X) n))
          /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out (GDo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_emit (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X) bytes)) m1 M
          /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (OUTB + olen) 1 1 n
               (fun i => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZChkAdl.bnth (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.fbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_input (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm ds))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_next_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X)) (Z.to_nat n)) (Z.to_nat i))).
Proof using HF HL HTABF RBR.   (* pin (           ): Rocq's Suggest Proof Using for the pristine port (c25) *)
  intros regs m1 m X size ra' spc HDI HAF Hret Hsz Hai Hni Hnl Hw Hcan Had Hti Hib Hla Hspc P1 P2 P10 P11 P12 n olen bytes.
  pose proof HDI as (HB & HR & (Ews & Ehs & Elbs)).
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & HM & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof HM as (HRC & HRD & HAG & MF & HGR).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (A0 & A1 & A2 & A3 & A4 & A5 & A6 & A7).
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI. unfold HIGHMEM_LO in HHI.
  pose proof HAF as (RTC & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & TB & HI & WW & WPB & WOUT & WIN).
  pose proof (dkf_open _ _ _ _ _ _ _ HF)
    as (FI & FK & FS & FW & FPV & FHD & FPB & FZ & FO & FSw & FWw & FPVw & FHDw & FPBw & FZw & FOw & FIN & FINw).
  pose proof (zrh_O _ _ _ _ _ _ _ HL) as UO.
  mappedF 6%nat M6. mappedF 7%nat M7.
  assert (En : n = rb_n6a X size) by reflexivity. assert (Eol : olen = Z.of_nat (length (cs_out_rev (ds_strm X)))) by reflexivity.
  assert (Hn0 : 0 <= n).
  { rewrite En. unfold rb_n6a, ReadBufB6a.rb_len6a. destruct (Z.ltb_spec (cs_avail_in (ds_strm X)) size); lia. }
  assert (Hns : n <= size).
  { rewrite En. unfold rb_n6a, ReadBufB6a.rb_len6a. destruct (Z.ltb_spec (cs_avail_in (ds_strm X)) size); lia. }
  assert (HBUF : 0 < rb_n6a X size -> BUFOK m (OUTB + olen) (rb_n6a X size)).
  { intros Hp. rewrite <- En in Hp |- *. unfold BUFOK.
    split; [rbl|].
    split; [pose proof A7 as A7'; unfold amem_rng, SHB, HIGHMEM_LO in A7'; rbd A7'|].
    split; [apartF 7%nat 8%nat A78; rbd A78|].
    split; [apartF 6%nat 7%nat A67; rbd A67|].
    split; [apartF 1%nat 7%nat A17; rbd A17|].
    split; [assert (Him : OUTB + olen + n <= IMG6A_LO \/ IMG6A_HI <= OUTB + olen)
              by (apply zrf_img_apart6a; [rbl | intros x Hx; unfold ZRF; cbn [in_franges]; do 7 right; left; rbl]);
            exact Him|].
    split; [apartF 0%nat 7%nat A07; rbd A07|].
    split; [intros x Hx; apply HGR; apply M7; rbl|].
    split; [apply H7; rbl|].
    split; [apply (asan_win_rwin m OUTB (OLEN0 + AV0)); [exact WOUT | rbl | rbl | rbl | rbl]|].
    split; [pose proof A7 as A7'; unfold amem_rng, SHB, HIGHMEM_LO in A7' |- *; rbd A7'|].
    split; [eapply rng_sub; [exact FO | rbl | rbl] | eapply wsr_subK; [exact FOw | rbl | rbl | rbl]]. }
  destruct (rb_call6aF regs m1 m X (OUTB + olen) size ra' spc HDI HAF Hret Hsz Hai Hni Hnl Hw Hcan Had Hti Hib Hspc
              P1 P2 P10 P11 P12 HBUF)
    as (R & M & Hms & R10 & R2 & Hfr & HZ & HP & HG').
  change (rb_n6a X size) with n in R10, HZ, HP.
  exists R, M. split; [exact Hms|]. split; [exact R10|]. split; [exact R2|]. split; [exact Hfr|].
  destruct (Z.eq_dec n 0) as [N0|N0].
  - (* nothing to read: only read_buf's frame moved *)
    pose proof (HZ N0) as Hag.
    split.
    { apply (AF_agree_gen _ _ _ _ _ _ _ _ _ _ _ HA [(spc - STK, STK)] m M HAF Hag);
        [intros x [Hx|[]]; rbl | intros x [Hx|[]]; rbl]. }
    split; [eapply agree_out_weaken; [exact Hag | intros x [Hx|[]]; cbn [in_franges]; left; exact Hx]|].
    split; [exact HG'|].
    split; [| intros Hc; exfalso; lia].
    intros _. apply (DI_agree6a ROM mem S p zp ds flush ra sp K FR HA m1 m M X _ HDI Hag);
      [intros x [Hx|[]]; rbl | intros x [Hx|[]]; apply MF; rbl | exact HG'].
  - assert (Npos : 0 < n) by lia.
    assert (Him : OUTB + olen + n <= IMG6A_LO \/ IMG6A_HI <= OUTB + olen)
      by (apply zrf_img_apart6a; [rbl | intros x Hx; unfold ZRF; cbn [in_franges]; do 7 right; left; rbl]).
    destruct (HP Npos) as (Hag & AGT).
    set (bs := fbytes (arr_get (cs_input (ds_strm ds))) (cs_next_in (ds_strm X)) (Z.to_nat n)) in *.
    assert (Ln : Z.of_nat (length bs) = n) by (unfold bs; rewrite fbytes_length; lia).
    assert (AGM : agree_out [(OUTB + olen, n); (strm, 112); (spc - STK, STK)] m M).
    { intros x Hx. cbn [in_franges] in Hx. rewrite (Hag x ltac:(cbn [in_franges]; tauto)). apply AGT. cbn [in_franges]. tauto. }
    split.
    { apply (AF_agree_gen _ _ _ _ _ _ _ _ _ _ _ HA _ m M HAF AGM); [af3 A7 Him | img3 Him]. }
    split; [eapply agree_out_weaken; [exact AGM|]; intros x Hx; cbn [in_franges] in Hx |- *; clear Him; lia|].
    split; [exact HG'|].
    split; [intros Hc; exfalso; lia|].
    intros _.
    (* the bytes at next_out on a base of their own, then the stream's four stores *)
    pose proof (DeflKit6a.DI_out_self _ _ _ _ _ _ _ _ _ _ _ HH m1 m X bs HDI ltac:(rbl)) as HDI0. cbv zeta in HDI0.
    change (Z.of_nat (length (cs_out_rev (ds_strm X)))) with olen in HDI0.
    assert (HDIt : DI (wbytes m (zw (OUTB + olen)) bs) (rb_tower6a m X (OUTB + olen) bs n)
                      (set_strm X (rbx_cs6a (ds_strm X) (ds_wrap X) n)))
      by exact (rb_strm_DI _ _ X n HDI0 Hni Hn0).
    assert (HGt : forall x, rb_tower6a m X (OUTB + olen) bs n x <> None -> M x <> None).
    { intros x Hx. destruct (in_franges_dec [(spc - STK, STK)] (bv_unsigned x)) as [Hin|Hout].
      - apply HG'. apply MF. destruct Hin as [Hin|[]]. rbl.
      - rewrite (Hag x Hout). exact Hx. }
    assert (HDIM : DI (wbytes m (zw (OUTB + olen)) bs) M (set_strm X (rbx_cs6a (ds_strm X) (ds_wrap X) n))).
    { apply (DI_agree6a ROM mem S p zp ds flush ra sp K FR HA _ _ M _ _ HDIt Hag); [intros x [Hx|[]]; rbl | | exact HGt].
      intros x [Hx|[]]. unfold rb_tower6a. do 5 apply wbytes_grows. apply MF. rbl. }
    split; [exact (DI_self6a _ M _ HDIM)|].
    split.
    { assert (El : Z.of_nat (length (cs_out_rev (cs_emit (ds_strm X) bytes))) = olen + n).
      { unfold cs_emit. dsred. rewrite List.rev_append_rev, length_app, length_rev.
        unfold bytes, arr_slice. rewrite arr_slice_nat_length. lia. }
      apply (agree_out_trans _ m1 m M).
      - eapply agree_out_weaken; [exact HAG|]. intros x Hx. unfold DeflKit6a.GDo in *. cbn [in_franges] in *.
        rewrite El. clear Him. lia.
      - eapply agree_out_weaken; [exact AGM|]. intros x Hx. unfold DeflKit6a.GDo. cbn [in_franges] in *. rewrite El.
        clear Him. unfold zsl_SIZE, ReadBufK6a.RB_STK6A, ReadBufK6a.RB_FR6A, AM_STK in *. lia. }
    (* the bytes at next_out survive the stream's stores and read_buf's frame *)
    pose proof (memcpy_dst_cells6a m (OUTB + olen) bs ltac:(rbl) ltac:(rbl)) as Cl0. rewrite Ln in Cl0.
    assert (Cl4 : cells s6a_segs (rb_tower6a m X (OUTB + olen) bs n) (OUTB + olen) 1 1 n (fun i => bnth bs (Z.to_nat i))).
    { unfold rb_tower6a. apartF 6%nat 7%nat A67.
      do 4 (apply cells_write_other; rewrite ?length_Z_to_le_bytes;
            [| cbn; rbl | rbl | rbl | rbl | cbn; rbl | cbn; rbd A67]).
      exact Cl0. }
    eapply cells_agree_out; [exact Hag | | cbn; rbl | rbl | rbl | exact Cl4].
    intros x Hx [Hin|[]]. apartF 0%nat 7%nat A07. rbd A07.
Qed.

End KitRb.
End FXG.
