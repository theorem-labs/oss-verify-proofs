(*            (ENT-H = A_infwHJRe.infw_entry2HA, part K;          ): ENT-H's KEEP clause (r1,                    ):
   across any M2 that agrees with m' outside the body's frame with the final record's footprint (InflA_CallAh.bodyXAH,
   that footprint inside the entry record's), fkfA and the crc tables' shadow at M2.        's A_ientK.ent_keepA runs
   on M2' = m' on the entry record's footprint and M2 elsewhere, which agrees with m' outside bodyXA; M2 and M2' then
   agree at every byte fkfA and the tables' shadow read, as the record is client memory apart from the frame F. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells Mem Step.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwEntry. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwHJRe. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_ientK.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZIBA Require IbE3aA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMem6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_CallB. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_CallF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_CallAh. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflHdSA.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).   
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

(** the record's footprint, decided *)
Definition obuf_in_sdecH (p : Z) (o : option (list Z)) (x : Z) :
  {InflHdSA.obuf_inA p o x} + {~ InflHdSA.obuf_inA p o x}.
Proof.
  destruct o as [l|]; cbn [InflHdSA.obuf_inA]; [| right; intros []].
  destruct (Z_le_dec p x) as [A|A]; [| right; lia].
  destruct (Z_lt_dec x (p + zlength l)) as [B|B]; [left; lia | right; lia].
Defined.

Definition hfp_sdecH (H : Z) (hb : InflHdSA.hbufsA) (g : gz_header) (x : Z) :
  {InflHdSA.hfpA6 H hb g x} + {~ InflHdSA.hfpA6 H hb g x}.
Proof.
  unfold InflHdSA.hfpA6.
  destruct (Z_le_dec H x) as [A|A]; [destruct (Z_lt_dec x (H + 80)) as [B|B]; [left; left; lia|]|];
    (destruct (obuf_in_sdecH (InflHdSA.hba_x hb) (gzh_extra g) x) as [X|X]; [left; right; left; exact X|]);
    (destruct (obuf_in_sdecH (InflHdSA.hba_n hb) (gzh_name g) x) as [N|N]; [left; right; right; left; exact N|]);
    (destruct (obuf_in_sdecH (InflHdSA.hba_c hb) (gzh_comment g) x) as [C|C]; [left; right; right; right; exact C|]);
    right; intros [Y|[Y|[Y|Y]]]; first [lia | exact (X Y) | exact (N Y) | exact (C Y)].
Defined.

(** a cell across a change that keeps its bytes *)
Lemma cell_eqonH : forall (M M' : mem) a (n : nat) v, 0 <= a -> a + Z.of_nat n < 2 ^ 64 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell s6a_segs M a n v -> (forall x : word, a <= bv_unsigned x < a + Z.of_nat n -> M' x = M x) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell s6a_segs M' a n v.
Proof.
  intros M M' a n v H0 H1 C He. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell in *. rewrite <- C.
  apply rdn_ext; rewrite u_zw_small by lia; [lia|]. intros x Hx. apply He. lia.
Qed.

Section KeepH.
  Context {rc : runConstT}.
  Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

  (** the KEEP clause at a header record (r1) *)
  Lemma ent_keepAh : forall (R0 : bvmap 5 word) (L : ABase.alayout) (m' : mem)
      (SP lo pv S inp n outp ocap W WN flush TOT0 F flagp : Z) (j0 j1 j2 : word) (jk : list byte)
      (hp : Z) (hb : InflHdSA.hbufsA) (hd : gz_header),
    ATOP + 4096 <= lo -> HIGHMEM_LO <= lo -> lo + A_infwStmt.INFW_STACK_A <= SP -> SP <= 2 ^ 47 ->
    ABase.ablk F (F + 64) -> F mod 64 = 0 ->
    ABase.ablk (ABase.al_fake L) (ABase.al_fake L + AFake_iface.FAKESZ) ->
    ABase.al_fake L <= F -> F + 64 <= ABase.al_fake L + AFake_iface.FAKESZ ->
    amem_rng pv 112 -> (pv + 112 <= F \/ F + 64 <= pv) ->
    amem_rng S 7176 -> (S + 7176 <= F \/ F + 64 <= S) ->
    0 <= ocap -> (0 < ocap -> amem_rng outp ocap /\ (outp + ocap <= F \/ F + 64 <= outp)) ->
    rw_cells psegs m' F [C8 j0; C8 j1; C8 j2; CB 32 jk; C8 (wz flagp)] -> shw psegs m' F 64 ->
    (forall x : word, bv_unsigned x = flagp -> m' x <> None) ->
    Ck6aStmt.ck_tabs_shz0 m' ->
    (* the entry record: client memory apart from the frame F *)
    (forall x, InflHdSA.hfpA6 hp hb hd x -> ~ (F <= x < F + 64) /\ (0 <= x < SHB \/ HIGHMEM_LO <= x < 2 ^ 47)) ->
    forall (M2 : mem) (g' : gz_header) (put0 put1 : Z), 0 <= put0 -> put1 <= ocap ->
      (forall x, InflHdSA.hfpA6 hp hb g' x -> InflHdSA.hfpA6 hp hb hd x) ->
      (forall x : word,
         ~ InflA_CallAh.bodyXAH (A_infwHJRe.infw_cvAh R0 SP pv S inp outp W n ocap WN flush TOT0 F L hp) hb g' put0 put1
             (bv_unsigned x) -> M2 x = m' x) ->
      (forall x, m' x <> None -> M2 x <> None) ->
      InflA_CallB.fkfA (A_infwHJRe.infw_cvAh R0 SP pv S inp outp W n ocap WN flush TOT0 F L hp) M2 flagp
      /\ Ck6aStmt.ck_tabs_shz0 M2.
  Proof.
    intros R0 L m' SP lo pv S inp n outp ocap W WN flush TOT0 F flagp j0 j1 j2 jk hp hb hd AL HL LS SP47 ABK F64 FKA
      FF FT PVA PVF SAM SF OC0 OPOS FRC SWF FLM CKT RECF M2 g' put0 put1 P0 P1 INC HK GR.
    set (M2' := fun x : word => if hfp_sdecH hp hb hd (bv_unsigned x) then m' x else M2 x).
    assert (HK' : forall x : word,
               ~ InflA_CallF.bodyXA (A_infwEntry.infw_cvA R0 SP pv S inp outp W n ocap WN flush TOT0 F L) put0 put1
                   (bv_unsigned x) -> M2' x = m' x).
    { intros x Hx. unfold M2'. destruct (hfp_sdecH hp hb hd (bv_unsigned x)) as [Y|Y]; [reflexivity|].
      apply HK. intros [B|B]; [exact (Hx B) | exact (Y (INC _ B))]. }
    assert (GR' : forall x, m' x <> None -> M2' x <> None).
    { intros x Hx. unfold M2'. destruct (hfp_sdecH hp hb hd (bv_unsigned x)); [exact Hx | exact (GR x Hx)]. }
    destruct (A_ientK.ent_keepA R0 L m' SP lo pv S inp n outp ocap W WN flush TOT0 F flagp j0 j1 j2 jk AL HL LS SP47
                ABK F64 FKA FF FT PVA PVF SAM SF OC0 OPOS FRC SWF FLM CKT M2' put0 put1 P0 P1 HK' GR')
      as (FKF & CK2).
    (* M2 and M2' agree off the entry record's footprint *)
    assert (EQ : forall x : word, ~ InflHdSA.hfpA6 hp hb hd (bv_unsigned x) -> M2 x = M2' x).
    { intros x Hx. unfold M2'. destruct (hfp_sdecH hp hb hd (bv_unsigned x)) as [Y|Y]; [exfalso; exact (Hx Y)|].
      reflexivity. }
    assert (MAP : forall x : word, M2' x <> None -> M2 x <> None).
    { intros x Hx. unfold M2' in Hx. destruct (hfp_sdecH hp hb hd (bv_unsigned x)); [exact (GR x Hx) | exact Hx]. }
    pose proof (@ATOP_lo rc) as ALo. pose proof (@ATOP_hi rc) as AHi.
    unfold ABase.ablk, ABase.AIMG_HI, ABase.KLS in ABK.
    split.
    - destruct FKF as (K1 & K2 & K3).
      unfold InflA_CallB.fkfA, A_infwHJRe.infw_cvAh. unfold A_infwEntry.infw_cvA in K1, K2, K3.
      cbn [ca_NF] in K1, K2, K3 |- *.
      split; [intros x Hx; exact (MAP x (K1 x Hx))|].
      split; [| intros x Hx; exact (MAP x (K3 x Hx))].
      apply (cell_eqonH M2' M2 (F + 56) 8 flagp ltac:(lia) ltac:(lia) K2).
      intros x Hx. apply EQ. intros Y. destruct (RECF _ Y) as (NF & _). apply NF. lia.
    - (* the crc tables' shadow: outside client memory, where M2 and M2' agree *)
      assert (AG : agree_out [(0, SHB); (HIGHMEM_LO, 2 ^ 47 - HIGHMEM_LO)] M2' M2).
      { intros x Hx. apply EQ. intros Y. destruct (RECF _ Y) as (_ & CL). apply Hx. cbn [in_franges].
        destruct CL as [CL|CL]; [left | right; left]; lia. }
      assert (DT : forall P len, 0 <= P -> P + len <= AddrAU.img_hi -> 0 < len ->
                disj_franges [(0, SHB); (HIGHMEM_LO, 2 ^ 47 - HIGHMEM_LO)] (shadow_of P) (Z.of_nat (nshz P len))).
      { intros P len H0 H1 H2 x Hx Hin. pose proof (A_ientK.tab_shK P len x H0 H1 H2 Hx) as TB.
        cbn [in_franges] in Hin. unfold SHB, HIGHMEM_LO in *. change (2 ^ 47) with 140737488355328 in Hin. lia. }
      pose proof CK2 as (T1 & T2 & T3).
      assert (BT1 : 0 <= AddrAU.d_crc_table /\ AddrAU.d_crc_table + 1024 <= AddrAU.img_hi) by (split; vm_compute; congruence).
      assert (BT2 : 0 <= AddrAU.d_crc_braid_table /\ AddrAU.d_crc_braid_table + 4096 <= AddrAU.img_hi)
        by (split; vm_compute; congruence).
      assert (BT3 : 0 <= AddrAU.d_x2n_table /\ AddrAU.d_x2n_table + 128 <= AddrAU.img_hi) by (split; vm_compute; congruence).
      split; [| split].
      + exact (ShadowE1.shz0_agree s6a_segs _ M2' M2 _ _ AG (DT AddrAU.d_crc_table 1024 ltac:(lia) ltac:(lia) ltac:(lia)) T1).
      + exact (ShadowE1.shz0_agree s6a_segs _ M2' M2 _ _ AG
                 (DT AddrAU.d_crc_braid_table 4096 ltac:(lia) ltac:(lia) ltac:(lia)) T2).
      + exact (ShadowE1.shz0_agree s6a_segs _ M2' M2 _ _ AG (DT AddrAU.d_x2n_table 128 ltac:(lia) ltac:(lia) ltac:(lia)) T3).
  Qed.
End KeepH.
