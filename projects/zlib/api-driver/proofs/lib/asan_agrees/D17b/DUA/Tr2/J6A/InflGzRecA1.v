(*            (shared C5               , rules               ):                               ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* ASan inflate(), H2 (              ,           ): the record stores of FLAGS / TIME / OS / EXLEN with the gz_header
   record H = ca_hd v <> 0 (the twins of        's InflHdHcrcA1.hrepA6_hcst): hrepA6 after head->text, head->time,
   head->xflags + head->os, head->extra := NULL, head->extra_len; hctxA for the new record; ZiHdKept.hrel to it. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateFast InflateArms Inflate
  InflateInv InflateInvC GzHeader InflateHead InflatePHead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMem6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zi Require ZiHdKept.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHdSA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHdFrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHdLoopA.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(* the cells of an hrepA6 goal after stores inside the struct: the stored cell (the outermost store, or the one under
   it), every other cell across agree_out *)
Local Ltac hr_cells HA DS M M' :=
  repeat (split; [first [ (unfold M'; apply cell_write_same; [lia | cbn; lia])
                        | (unfold M'; apply cell_write_other; [apply cell_write_same; [lia | cbn; lia] | lia | cbn; lia
                                                               | lia | cbn; lia | cbn; lia])
                        | (eapply (cell_agree_out _ _ M M'); [exact HA | apply DS; cbn; lia | lia | cbn; lia
                                                              | eassumption]) ] |]).

Local Ltac hr_pre HC HR :=
  let Sx := fresh "Sx" in let Sn := fresh "Sn" in let Sc := fresh "Sc" in
  destruct HC as (_ & Sx & Sn & Sc & _);
  destruct HR as (?Hh0 & ?Hhal & ?Hh80 & ?Himg & ?Ham & ?Hmap & ?Hshz & ?Ctext & ?Ctime & ?Cxfl & ?Cos & ?Cext & ?Cxl
                  & ?Cxm & ?Cnm & ?Cnmm & ?Ccm & ?Ccmm & ?Chcrc & ?Cdone & ?Rtime & ?Rxl & ?Rxm & ?Rnmm & ?Rcmm & ?Rtext
                  & ?Rxfl & ?Ros & ?Rhcrc & ?Rdone & ?Bx & ?Bn & ?Bc);
  cbn [gzh_text gzh_time gzh_xflags gzh_os gzh_extra gzh_extra_len gzh_extra_max gzh_name gzh_name_max gzh_comment
       gzh_comm_max gzh_hcrc gzh_done] in *.

Section HS.
  Variable v : icvA.
  Variable RNG : footprint.
  Local Abbreviation H := (ca_hd v).

  (** stores inside [H + o, H + o + n): the agree, growth, apartness and client facts *)
  Local Ltac hr_frame M M' o n :=
    let HA := fresh "HA" in let Hg := fresh "Hg" in let DS := fresh "DS" in let DB := fresh "DB" in
    let FC := fresh "FC" in
    assert (HA : agree_out [(H + o, n)] M M')
      by (unfold M'; repeat (apply agree_out_wbytes; [| lia | rewrite length_Z_to_le_bytes'; cbn; lia
                                                      | intros y Hy; rewrite length_Z_to_le_bytes' in Hy; cbn [in_franges];
                                                        cbn in Hy; lia]);
          apply agree_out_refl);
    assert (Hg : forall x, M x <> None -> M' x <> None)
      by (intros x Hx; unfold M'; repeat apply wbytes_grows; exact Hx);
    assert (DS : forall a k, a + k <= H + o \/ H + o + n <= a -> disj_franges [(H + o, n)] a k)
      by (intros a k A x Hx Hin; cbn [in_franges] in Hin; lia);
    assert (DB : forall p ob, sep H 80 (match ob with Some l => p | None => H end)
                                       (match ob with Some l => zlength l | None => 0 end) ->
                 forall x, in_franges [(H + o, n)] x -> ~ obuf_inA p ob x)
      by (intros p [l|] Hs x Hx Hin; cbn [in_franges obuf_inA] in *; [unfold sep in Hs; lia | exact Hin]);
    assert (FC : forall y, in_franges [(H + o, n)] y -> exists a k, amem_rng a k /\ a <= y < a + k)
      by (intros y Hy; exists H, 80; cbn [in_franges] in Hy; split; [assumption | lia]).

  Local Ltac hr_body M M' o n :=
    match goal with Ham : amem_rng H 80 |- _ =>
      let Ham' := fresh "Ham'" in pose proof Ham as Ham'; unfold amem_rng, SHB, HIGHMEM_LO in Ham' end;
    hr_frame M M' o n;
    match goal with
    | HA : agree_out _ M M', Hg : forall x, M x <> None -> M' x <> None,
      DS : forall a k, _ -> disj_franges _ a k, DB : forall p ob, _ -> forall x, _ -> ~ obuf_inA p ob x,
      FC : forall y, _ -> exists a k, _ |- _ =>
      unfold hrepA6;
      cbn [gzh_text gzh_time gzh_xflags gzh_os gzh_extra gzh_extra_len gzh_extra_max gzh_name gzh_name_max gzh_comment
           gzh_comm_max gzh_hcrc gzh_done gzh_set_text gzh_set_time gzh_set_xflags gzh_set_os gzh_set_extra
           gzh_set_extra_len optrA];
      split; [assumption|]; split; [assumption|]; split; [assumption|]; split; [assumption|]; split; [assumption|];
      split; [match goal with Hm : mapped M H 80 |- _ => intros x Hx; apply Hg, Hm, Hx end|];
      split; [match goal with Hz : shz0 s6a_segs M H 80, Hm : amem_rng H 80 |- _ =>
                apply (shz0_agree s6a_segs [(H + o, n)] M M' H 80 HA); [| exact Hz];
                intros y Hy Hin; cbn [in_franges] in Hin; destruct Hin as [Hin|[]];
                exact (client_not_shadow H 80 H 80 y Hm Hm ltac:(lia) ltac:(lia) Hy) end|];
      hr_cells HA DS M M';
      repeat match goal with |- (_ <= _ < _) /\ _ => split; [first [assumption | lia]|] end;
      repeat (first [ exact I
                    | (split; [exact I |])
                    | (split; [eapply obufA_agree; [eassumption | exact HA | exact Hg | apply DB; assumption
                                                    | apply (obuf_shA0_client _ M); [eassumption | exact FC]] |])
                    | (eapply obufA_agree; [eassumption | exact HA | exact Hg | apply DB; assumption
                                            | apply (obuf_shA0_client _ M); [eassumption | exact FC]]) ])
    end.

  (** head->text := t (FLAGS) *)
  Lemma hrepA6_text : forall hb g (M : word -> option byte) (t : Z),
    hctxA v RNG hb g -> hrepA6 M H hb g -> 0 <= t < 2 ->
    hrepA6 (wbytes M (zw (H + 0)) (Z_to_le_bytes 4 t)) H hb (gzh_set_text g t).
  Proof using.
    intros hb g M t HC HR Ht. destruct g as [gt gtm gxf gos gx gxl gxm gn gnm gc gcm gh gd].
    cbn [gzh_set_text] in *. hr_pre HC HR.
    set (M' := wbytes M (zw (H + 0)) (Z_to_le_bytes 4 t)).
    hr_body M M' 0 4.
  Qed.

  (** head->time := t (TIME) *)
  Lemma hrepA6_time : forall hb g (M : word -> option byte) (t : Z),
    hctxA v RNG hb g -> hrepA6 M H hb g -> 0 <= t < 2 ^ 64 ->
    hrepA6 (wbytes M (zw (H + 8)) (Z_to_le_bytes 8 t)) H hb (gzh_set_time g t).
  Proof using.
    intros hb g M t HC HR Ht. destruct g as [gt gtm gxf gos gx gxl gxm gn gnm gc gcm gh gd].
    cbn [gzh_set_time] in *. hr_pre HC HR.
    set (M' := wbytes M (zw (H + 8)) (Z_to_le_bytes 8 t)).
    hr_body M M' 8 8.
  Qed.

  (** head->xflags := xf, head->os := os (OS) *)
  Lemma hrepA6_xfos : forall hb g (M : word -> option byte) (xf os : Z),
    hctxA v RNG hb g -> hrepA6 M H hb g -> - 2 ^ 31 <= xf < 2 ^ 31 -> - 2 ^ 31 <= os < 2 ^ 31 ->
    hrepA6 (wbytes (wbytes M (zw (H + 16)) (Z_to_le_bytes 4 xf)) (zw (H + 20)) (Z_to_le_bytes 4 os)) H hb
           (gzh_set_os (gzh_set_xflags g xf) os).
  Proof using.
    intros hb g M xf os HC HR Hxf Hos. destruct g as [gt gtm gxf gos gx gxl gxm gn gnm gc gcm gh gd].
    cbn [gzh_set_os gzh_set_xflags] in *. hr_pre HC HR.
    set (M' := wbytes (wbytes M (zw (H + 16)) (Z_to_le_bytes 4 xf)) (zw (H + 20)) (Z_to_le_bytes 4 os)).
    hr_body M M' 16 8.
  Qed.

  (** head->extra := NULL (EXLEN, FEXTRA clear) *)
  Lemma hrepA6_xnull : forall hb g (M : word -> option byte),
    hctxA v RNG hb g -> hrepA6 M H hb g ->
    hrepA6 (wbytes M (zw (H + 24)) (Z_to_le_bytes 8 0)) H hb (gzh_set_extra g None).
  Proof using.
    intros hb g M HC HR. destruct g as [gt gtm gxf gos gx gxl gxm gn gnm gc gcm gh gd].
    cbn [gzh_set_extra] in *. hr_pre HC HR.
    set (M' := wbytes M (zw (H + 24)) (Z_to_le_bytes 8 0)).
    hr_body M M' 24 8.
  Qed.

  (** head->extra_len := L (EXLEN, FEXTRA set) *)
  Lemma hrepA6_xlen : forall hb g (M : word -> option byte) (L : Z),
    hctxA v RNG hb g -> hrepA6 M H hb g -> 0 <= L < 2 ^ 32 ->
    hrepA6 (wbytes M (zw (H + 32)) (Z_to_le_bytes 4 L)) H hb (gzh_set_extra_len g L).
  Proof using.
    intros hb g M L HC HR HL. destruct g as [gt gtm gxf gos gx gxl gxm gn gnm gc gcm gh gd].
    cbn [gzh_set_extra_len] in *. hr_pre HC HR.
    set (M' := wbytes M (zw (H + 32)) (Z_to_le_bytes 4 L)).
    hr_body M M' 32 4.
  Qed.

  (** hctxA and hrel to the new records *)
  Lemma hctxA_scalar : forall hb g g', hctxA v RNG hb g ->
    gzh_extra g' = gzh_extra g -> gzh_name g' = gzh_name g -> gzh_comment g' = gzh_comment g ->
    gzh_extra_max g' = gzh_extra_max g -> gzh_name_max g' = gzh_name_max g -> gzh_comm_max g' = gzh_comm_max g ->
    hctxA v RNG hb g'.
  Proof using.
    intros hb g g' HC E1 E2 E3 E4 E5 E6. unfold hctxA in *. unfold hfpA6 in *.
    rewrite E1, E2, E3, E4, E5, E6. exact HC.
  Qed.

  Lemma hctxA_xnull : forall hb g, hctxA v RNG hb g -> hctxA v RNG hb (gzh_set_extra g None).
  Proof using.
    intros hb [gt gtm gxf gos gx gxl gxm gn gnm gc gcm gh gd]
      (HF & Sx & Sn & Sc & Fx & Fn & Fc & Pxn & Pxc & Pnc & RH & RHs & Rx & Rn & Rc & SCR & Shx & Shn & Shc).
    cbn [gzh_set_extra gzh_extra gzh_name gzh_comment gzh_extra_max gzh_name_max gzh_comm_max] in *.
    unfold hctxA. cbn [gzh_set_extra gzh_extra gzh_name gzh_comment gzh_extra_max gzh_name_max gzh_comm_max].
    split.
    { intros x Hx. apply HF. unfold hfpA6 in *. cbn [gzh_set_extra gzh_extra gzh_name gzh_comment obuf_inA] in *.
      destruct Hx as [A|[A|[A|A]]]; [left; exact A | contradiction | right; right; left; exact A
                                    | right; right; right; exact A]. }
    split; [unfold sep; lia|]. split; [exact Sn|]. split; [exact Sc|].
    split; [exact I|]. split; [exact Fn|]. split; [exact Fc|].
    split; [exact I|]. split; [exact I|]. split; [exact Pnc|].
    split; [exact RH|]. split; [exact RHs|]. split; [exact I|]. split; [exact Rn|]. split; [exact Rc|].
    split; [exact SCR|]. split; [exact I|]. split; [exact Shn | exact Shc].
  Qed.

  Lemma hrel_xnull : forall g, ZiHdKept.hrel g (gzh_set_extra g None).
  Proof using.
    intros [gt gtm gxf gos gx gxl gxm gn gnm gc gcm gh gd]. unfold ZiHdKept.hrel.
    cbn [gzh_set_extra gzh_extra gzh_name gzh_comment gzh_extra_max gzh_name_max gzh_comm_max].
    split; [exact I|]. split; [apply ZiHdKept.bk_refl|]. split; [apply ZiHdKept.bk_refl|]. repeat split.
  Qed.
End HS.
End FXG.
