(*            (shared C5               , rules                ):                             ,                 11-15 text                          (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                RETARGET (   ,           ,            ): FRi and FRis carried the 11-15 image range and image-shadow
   literals; on AU they state the placed AU DeflKitF6a's forms (DKF / dkf_open / dkf_imgsh,     ), as DflA6a_1          
   DATA CHECK: no literal here comes from image contents. decscan (          , image upper bounds included) finds no other
   decimal inside either image or its shadow; the hex literals are offsets added to the deflate function (dis-compared
   EQUAL Both vs AU,                                   ); the rest are sizes (frames, stack windows, the configuration
   table's 160 bytes), deflate_state / z_stream offsets, C constants, the shadow base and bit bounds. 0 replay lines. *)
(* b4 (seat of             ): deflate() on the both image, an lz function called from the block part at the kit's level (call_lzA) and the re-anchor after it; made by                              from the ASan text. The text walks no code of its own: the only changes are deflate()'s frame (256 bytes; ASan 336) and the shadow base's two cells. The other comments are the ASan text's. *)
(* reloc14 08639082018728ea491b3a2a05edda08 *)
(*                    (ASan deflate() G4, footprint form): an lz function called from deflate()'s block part (call_lzA, over DeflBlkApiF6a.lz_contract6aF), with the callee's DKHA / DKF at the call (dkha_callA) and the re-anchor after it (unit-d       ,               ). An lz call may change build_tree's fake frame (FrameA.fake_out L), which lies outside the kit's regions Fd, so DI's BR half (anchored at the call's memory mem) cannot hold after it. The new anchor is m0 = mem with the call's bytes on fake_out (mfrA); dkha_fakeA: the kit's DKHA holds at m0 when fake_out is apart from every kit region, from their shadow and from the image (FAKEA). Kit: DflA6a_1's (               ). lz_contract6aF r3: call_lzA takes the state's window (r3's (a)) and gives (b) from FAKEA. lz_contract6aF r4: call_lzA takes W2 (at the call's ds; the input array is the call's), deflate()'s stack window's shadow (W3 on the callee's window by shrng_sub9), W4 and W5, and hands on the call's item (f). DeflStgA r2: call_lzA also gives the re-anchored memory's keep of LB outside deflate()'s frame (keep_mfrA). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib BuildTreeLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflBlkApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKit6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrSmallApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflStgA.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac symex_read_hook ::= sh_rd.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Defl6_5_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflPremA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflBlkApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TreesApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtFrameFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TreesRodA6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DflA6a_1.
Import DflA6a_1.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section Walk.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word)
          (sp : Z) (RNG : footprint) (K : Z).
Local Abbreviation W := (p_window p).
Local Abbreviation PV := (p_prev p).
Local Abbreviation HD := (p_head p).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation strm := (p_strm p).
Local Abbreviation INP := (zp_in zp).
Local Abbreviation OUTB := (zp_out zp).
Local Abbreviation ws := (ds_w_size ds).
Local Abbreviation hs := (ds_hash_size ds).
Local Abbreviation lbs := (ds_lit_bufsize ds).
Local Abbreviation PBL := (ds_lit_bufsize ds * 4).
Local Abbreviation OLEN0 := (Z.of_nat (length (cs_out_rev (ds_strm ds)))).
Local Abbreviation AV0 := (cs_avail_out (ds_strm ds)).
Local Abbreviation SP := (sp - 256).
Local Abbreviation FR := DEFL_FR6a.
Hypothesis HA : DKHA ROM mem S p zp ds flush ra sp K FR.
Hypothesis HF : DKF RNG K S sp p zp ds.
Let HH : DKH ROM mem S p zp ds flush ra sp K FR := dka_h _ _ _ _ _ _ _ _ _ _ _ HA.
Local Abbreviation DI := (DeflKit6a.DI ROM mem S p zp ds sp K FR).
Local Abbreviation AF := (AF6a S p zp ds sp K FR).
Let HL : ZRH6a K mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.

(** * The footprint facts as the walk's accesses meet them *)
Lemma FRf : rng RNG (sp - K) K.
Proof using HF. exact (proj1 (proj2 (dkf_open _ _ _ _ _ _ _ HF))). Qed.
Lemma FRi : rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo).
Proof using HF. exact (proj1 (dkf_open _ _ _ _ _ _ _ HF)). Qed.
Lemma FRis : rng RNG (shadow_of AddrAU.img_lo) (shadow_of AddrAU.img_hi - shadow_of AddrAU.img_lo).
Proof using HF. exact (dkf_imgsh _ _ _ _ _ _ _ HF). Qed.
Lemma FRs : rng RNG S 5968.
Proof using HF. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & H & _). exact H. Qed.
Lemma FRp : rng RNG PB PBL.
Proof using HF. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & H & _). exact H. Qed.
Lemma FRz : rng RNG strm 112.
Proof using HF. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & H & _). exact H. Qed.
Lemma FRsd : rng RNG (S / 2 ^ 3 + 2147450880) ((S + 5968 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1).
Proof using HF HH.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & HS & _). unfold ds6_SIZE in HS.
  exact (wsr_divK RNG S 5968 ltac:(lia) ltac:(lia) H).
Qed.
Lemma FRpd : rng RNG (PB / 2 ^ 3 + 2147450880) ((PB + PBL - 1) / 2 ^ 3 - PB / 2 ^ 3 + 1).
Proof using HF HWF.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & _ & _ & HP & _).
  pose proof (wf_lbs _ HWF) as Wlbs.
  exact (wsr_divK RNG PB PBL ltac:(lia) ltac:(lia) H).
Qed.
Lemma FRzd : rng RNG (strm / 2 ^ 3 + 2147450880) ((strm + 112 - 1) / 2 ^ 3 - strm / 2 ^ 3 + 1).
Proof using HF HH.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & _ & _ & _ & Hz & _). unfold zsl_SIZE in Hz.
  exact (wsr_divK RNG strm 112 ltac:(lia) ltac:(lia) H).
Qed.

Local Ltac div_lia0 :=
  repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
  Z.div_mod_to_equations; lia.
Local Ltac acc_by H := eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | lia].
Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- acc_in _ (zw (?X / 2 ^ 3 + _), _) =>
      lazymatch X with
      | context [p_strm p] => eapply (rng_acc_litZ _ _ _ _ _ _ FRzd); [reflexivity | lia | div_lia0]
      | context [p_pending_buf p] => eapply (rng_acc_litZ _ _ _ _ _ _ FRpd); [reflexivity | lia | div_lia0]
      | context [S] => eapply (rng_acc_litZ _ _ _ _ _ _ FRsd); [reflexivity | lia | div_lia0]
      | _ => eapply (rng_acc_litZ _ _ _ _ _ _ FRis); [reflexivity | lia | div_lia0]
      end
  | |- acc_in _ (zw ?E, _) =>
      lazymatch E with
      | context [sp] => acc_by FRf
      | context [p_strm p] => acc_by FRz
      | context [p_pending_buf p] => acc_by FRp
      | context [S] => acc_by FRs
      | _ => first [acc_by FRi | acc_by FRis]
      end
  end.

(** * AF across a store into the walk's own frame [sp - FR, sp) *)
Lemma AF_wbytes_topD : forall (m : word -> option byte) (b : Z) bs,
  AF m -> sp - FR <= b -> b + Z.of_nat (length bs) <= sp -> AF (wbytes m (zw b) bs).
Proof using HL.
  intros m b bs HAF Hb0 Hb1. pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  unfold HIGHMEM_LO in HHI.
  apply (AF_agree_gen _ _ _ _ _ _ _ _ _ _ _ HA [(b, Z.of_nat (length bs))] m); [exact HAF | | | ].
  - apply agree_out_wbytes; [apply agree_out_refl | lia | lia | apply sub_franges_here; lia].
  - intros x [Hx|[]]. cbn in Hx. unfold SHB, HIGHMEM_LO. unfold DEFL_FR6a in *. lia.
  - intros x [Hx|[]] Hi. cbn in Hx. apply (zrh_img _ _ _ _ _ _ _ HL x); [| exact Hi].
    unfold ZRF. cbn [in_franges]. left. unfold DEFL_FR6a in *. lia.
Qed.

(* a spill read whose value is a shadow address: its bound goes through the division *)
Local Ltac spill_rd :=
  lazymatch goal with
  | |- exists bs, rdn ?sg ?m (zw ?a) ?n = Some bs /\ bytes_le_to_Z bs = ?v =>
      match goal with
      | H : rdn sg m (zw a) n = Some (Z_to_le_bytes n _) |- _ =>
          eapply symex_read_le; [exact H |];
          rewrite Z.mod_small; [reflexivity |];
          repeat match goal with H' : context [_ / 2 ^ 3] |- _ => clear H' end;
          change (2 ^ 3) with 8; Z.div_mod_to_equations; lia
      end
  end.

Local Ltac side_closer :=
  try solve [ assumption
            | first [ lia
                    | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia);
                      rewrite ?Z.mod_small by lia; lia ]
            | change (2 ^ 3) with 8 in *; zcond_close
            | match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ =>
                rewrite H; first [ f_equal; lia
                                 | lazymatch goal with |- zw ?a = zw ?b =>
                                     lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                       apply bv_eq; vm_compute; reflexivity end end end ] end
            | match goal with H : getr ?rs ?r = ?w |- getr ?rs ?r = ?w => exact H end
            | symex_read_auto
            | sh_rd
            | rewrite Z.mod_small by lia; sh_rd
            | symex_sok_auto
            | symex_store_auto
            | intros; first [apply Z.mod_pos_bound; lia | lia]
            | change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia
            | symexF_acc
            | spill_rd ].

(* the value variables 32 .. 35 every run carries: S, SP, flush, strm *)
Definition dfVBA : bounds := [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 6); (35%nat, 2 ^ 63)].

Local Ltac run_cfg C0 pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dfVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  let C := eval vm_compute in C0 in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF s6a_segs C fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac reg1 HR Hfr :=
  first [ fr_weak Hfr
        | lazymatch goal with |- getr ?R ?r = _ => rewrite (Hfr r eq_refl); assumption end
        | let A := fresh "A" in
          lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A;
            first [ assumption
                  | lazymatch goal with |- ?a = ?a => reflexivity end
                  | f_equal; lia
                  | f_equal; repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
                  | rewrite zw_u; first [assumption | reflexivity]
                  | lazymatch goal with |- zw ?a = _ => lazymatch isZcst a with true => apply bv_eq; vm_compute; reflexivity end end ] end ].

Lemma cell_write_same_eqD : forall M a b (w : nat) v v',
  b = a -> v' = v -> 0 <= a -> a + Z.of_nat w <= 2 ^ 64 -> cell s6a_segs (wbytes M (zw b) (Z_to_le_bytes w v')) a w v.
Proof. intros M a b w v v' -> -> Ha Hw. apply cell_write_same; assumption. Qed.

(* a stored value against the frame fact's: arithmetic, the alignment of S, the six flush values *)
Local Ltac val_eq :=
  first [ reflexivity | lia
        | rewrite land7_4D by lia; reflexivity
        | rewrite mod8_offD by assumption; reflexivity
        | repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
        | let E := fresh "E" in
          assert (E : flush = 0 \/ flush = 1 \/ flush = 2 \/ flush = 3 \/ flush = 4 \/ flush = 5)
            by (pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH); lia);
          destruct E as [E|[E|[E|[E|[E|E]]]]]; rewrite E; reflexivity
        | apply bv_eq; vm_compute; reflexivity ].

(* frame cells over a tower of frame stores: the offsets from the frame base decide apartness by computation *)
Lemma cell_wo_offD : forall M (B c1 c2 : Z) (w2 : nat) bs v,
  cell s6a_segs M (B + c2) w2 v ->
  ((0 <=? c1) && (c1 + Z.of_nat (length bs) <=? 256) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 256)
    && ((c1 + Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? c1)))%bool = true ->
  0 <= B -> B + 256 <= 2 ^ 64 ->
  cell s6a_segs (wbytes M (zw (B + c1)) bs) (B + c2) w2 v.
Proof using .
  intros M B c1 c2 w2 bs v Hc Hb HB0 HB1.
  apply andb_prop in Hb as [Hb H5]. apply andb_prop in Hb as [Hb H4]. apply andb_prop in Hb as [Hb H3].
  apply andb_prop in Hb as [H1 H2]. apply Z.leb_le in H1, H2, H3, H4.
  apply cell_write_other; [exact Hc | lia | lia | lia | lia |].
  apply Bool.orb_true_iff in H5. destruct H5 as [H5|H5]; apply Z.leb_le in H5; lia.
Qed.

Lemma cell_wo_off0D : forall M (B c2 : Z) (w2 : nat) bs v,
  cell s6a_segs M (B + c2) w2 v ->
  ((Z.of_nat (length bs) <=? 256) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 256)
    && ((Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? 0)))%bool = true ->
  0 <= B -> B + 256 <= 2 ^ 64 ->
  cell s6a_segs (wbytes M (zw B) bs) (B + c2) w2 v.
Proof using .
  intros M B c2 w2 bs v Hc Hb HB0 HB1. replace (zw B) with (zw (B + 0)) by (f_equal; lia).
  apply cell_wo_offD; [exact Hc | | exact HB0 | exact HB1]. rewrite Z.add_0_l. exact Hb.
Qed.

Local Ltac frame_cells :=
  repeat (first [ apply cell_write_same_at; [reflexivity | lia | cbn; lia]
                | apply cell_write_same_eqD; [reflexivity | val_eq | lia | cbn; lia]
                | apply cell_write_same_at; [lia | lia | cbn; lia]
                | apply cell_write_same_eqD; [lia | val_eq | lia | cbn; lia]
                | lazymatch goal with HB0 : 0 <= sp - 256, HB1 : sp - 256 + 256 <= 2 ^ 64 |- _ =>
                    first [ apply cell_wo_offD; [ | vm_compute; reflexivity | exact HB0 | exact HB1]
                          | apply cell_wo_off0D; [ | vm_compute; reflexivity | exact HB0 | exact HB1] ] end
                | apply cell_write_other;
                  [ | lia | cbn; lia | lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia ] ]);
  try assumption.

Local Ltac clear_aparts := repeat match goal with H : _ \/ _ |- _ => clear H end.

(* the base memory's change across a run's own-frame stores *)
Local Ltac own_agree :=
  repeat (apply agree_out_wbytes; [| lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                                 | rewrite ?length_Z_to_le_bytes; cbn; apply sub_franges_here; lia]);
  apply agree_out_refl.

Local Ltac apartF i j H :=
  pose proof (apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6_SIZE, dsl_SIZE, zsl_SIZE in H.

Lemma wbytes_localD : forall bs (m m' : word -> option byte) (a x : word),
  m x = m' x -> wbytes m a bs x = wbytes m' a bs x.
Proof using .
  induction bs as [|b bs IH]; intros m m' a x H; cbn [wbytes]; [exact H|].
  apply IH. cbv beta. destruct (bv_eqb x a); [reflexivity | exact H].
Qed.

(* DeflKit6a's DI_st_top for any base memory m1: a store into the walk's own frame, made on both memories *)
Lemma DI_st_top2D : forall m1 m X (a : Z) bs,
  DI m1 m X -> sp - FR <= a -> a + Z.of_nat (length bs) <= sp -> DI (wbytes m1 (zw a) bs) (wbytes m (zw a) bs) X.
Proof using HL.
  intros m1 m X a bs (HB & HR & HS3) Ha0 Ha1.
  pose proof (dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH) as HRL.
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  unfold DEFL_FR6a in *.
  split; [apply (BR_st_frame _ _ _ _ _ _ _ _ _ _ _ HH); [exact HB | unfold DEFL_FR6a; lia | lia]|].
  split; [| exact HS3]. unfold RZ.
  split; [apartF 0%nat 2%nat A; apply cells_write_other; try lia; exact Cw|].
  split; [apartF 0%nat 3%nat A; apply cells_write_other; try lia; exact Cp|].
  split; [apartF 0%nat 4%nat A; apply cells_write_other; try lia; exact Ch|].
  split; [apartF 0%nat 6%nat A; apply zsl_scalars_frame; unfold zsl_SIZE; try lia; exact Zs|].
  split; [apartF 0%nat 8%nat A; unfold zsl_input in *; rewrite Ein in *; apply cells_write_other; try lia; exact Zi|].
  split; [apartF 0%nat 7%nat A; unfold zsl_outA6a in *; apply cells_write_other; try lia; exact Zo|].
  split; [| exact HC].
  unfold RZmisc.
  split; [apply (trees_rod_clear_wr R6a _ _ HRC); (apply wr_ok_wbytes; [apply wr_ok_refl | intros x Hx; apply MF; lia | lia | lia])|].
  split.
  { refine (rom_agree6a ROM [(a, Z.of_nat (length bs))] m _ HRL HRD _ _).
    - apply agree_out_wbytes; try lia; [apply agree_out_refl | apply sub_franges_here; lia].
    - intros x Hx. cbn in Hx. apply (zrh_img _ _ _ _ _ _ _ HL x). unfold ZRF. cbn [in_franges]. lia. }
  split; [intros x Hx; apply wbytes_localD; exact (HAG x Hx)|]. split; [apply mapped_wbytes; exact MF|].
  intros x Hx. apply wbytes_grows. exact (HGR x Hx).
Qed.

(* DI and AF across the stores of a run into the walk's own frame *)
Local Ltac dia_top HDI HAF M :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      dia_top HDI HAF M1;
      lazymatch goal with
      | H1 : DeflKit6a.DI _ _ _ _ _ _ _ _ _ ?mb M1 ?X, H1' : AF6a _ _ _ _ _ _ _ M1 |- _ =>
          let H2 := fresh "HDI" in let H2' := fresh "HAF" in
          pose proof (DI_st_top2D mb M1 X a bs H1 ltac:(unfold DEFL_FR6a; lia)
                        ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2;
          pose proof (AF_wbytes_topD M1 a bs H1' ltac:(unfold DEFL_FR6a; lia)
                        ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2';
          clear H1 H1'
      end
  | _ => let H := fresh "HDI" in pose proof HDI as H; let H' := fresh "HAF" in pose proof HAF as H'
  end.

(** * The scalar stores the front and the stages make: status (S + 8), wrap (S + 48), last_flush (S + 76), and the
    stream's msg (strm + 48) and adler (strm + 96) (U: Defl6u_1's BR_st / DI_st, Defl6u_E8's DI_st_msg) *)
Local Abbreviation BRm := (BR s6a_segs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_l_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_d_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_bl_desc
                              (DeflKit6a.Fd S p zp ds sp K) mem S p PBL).
Local Ltac other9D A := apply cells_write_other; rewrite ?length_Z_to_le_bytes; try (cbn; lia); exact A.
Local Ltac scalar_headD UPD :=
  intros m s v HB; pose proof HB as (A & B & C & D & E & G & H & I & J);
  pose proof (BRH_d _ _ _ _ _ _ _ _ _ _ _ HH) as (HS & HPB & Hdisj & _); unfold BitsLib.BR, ds6_SIZE, dsl_SIZE in *;
  split; [apply UPD; unfold ds6_SIZE, dsl_SIZE; try lia; exact A|];
  split; [unfold ds6a_arrays in *; apply arrays_write_gap; rewrite ?length_Z_to_le_bytes; unfold dsl_SIZE; try (cbn; lia); exact B|];
  split; [exact C|];
  split; [dsred; other9D D|];
  split; [dsred; exact E|];
  split; [apply agree_out_wbytes; rewrite ?length_Z_to_le_bytes; try (cbn; lia);
          [exact G | intros x Hx; apply (HFS_d S p zp ds sp K); cbn in Hx; unfold ds6_SIZE, dsl_SIZE; lia]|];
  split; [apply mapped_wbytes; exact H|]; split; [apply mapped_wbytes; exact I|];
  intros x Hx; apply wbytes_grows; exact (J x Hx).

Lemma BR_st_statusD : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 8)) (Z_to_le_bytes 4 v)) (set_status s v).
Proof using HH. scalar_headD (dsl_upd_status s6a_segs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_l_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_d_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_bl_desc). Qed.
Lemma BR_st_wrapD : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 48)) (Z_to_le_bytes 4 v)) (set_wrap s v).
Proof using HH. scalar_headD (dsl_upd_wrap s6a_segs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_l_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_d_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_bl_desc). Qed.
Lemma BR_st_last_flushD : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 76)) (Z_to_le_bytes 4 v)) (set_last_flush s v).
Proof. scalar_headD (dsl_upd_last_flush s6a_segs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_l_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_d_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_bl_desc). Qed.

Local Ltac di_scalarD BRL :=
  intros m1 m X v a HDI Ea; subst a; destruct HDI as (HB & HR & HS3); split;
  [ apply BRL; exact HB
  | split; [ dsred; eapply (RZ_st_S _ _ _ _ _ _ _ _ _ _ _ HH); [exact HR | exact HB | lia | rewrite length_Z_to_le_bytes; lia]
           | dsred; exact HS3 ] ].

Lemma DI_st_statusD : forall m1 m X v a, DI m1 m X -> a = S + 8 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 4 v)) (set_status X v).
Proof using HH. di_scalarD BR_st_statusD. Qed.
Lemma DI_st_wrapD : forall m1 m X v a, DI m1 m X -> a = S + 48 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 4 v)) (set_wrap X v).
Proof using HH. di_scalarD BR_st_wrapD. Qed.
Lemma DI_st_last_flushD : forall m1 m X v a, DI m1 m X -> a = S + 76 ->
  DI m1 (wbytes m (zw a) (Z_to_le_bytes 4 v)) (set_last_flush X v).
Proof. di_scalarD BR_st_last_flushD. Qed.

Lemma zsl_upd_msgD : forall mem' strm' p' S' st v,
  zsl_scalars s6a_segs mem' strm' p' S' st -> 0 <= strm' -> strm' + zsl_SIZE <= 2 ^ 64 ->
  zsl_scalars s6a_segs (wbytes mem' (zw (strm' + 48)) (Z_to_le_bytes 8 (zp_msg p' v))) strm' p' S' (cset_msg st v).
Proof using .
  intros mem' strm' p' S' st v H HS0 HS1.
  exact (fields_write_field s6a_segs mem' strm' _ _ zsl_SIZE 6 48 8%nat (zp_msg p' v) H eq_refl
           ltac:(vm_compute; reflexivity) zsl_layout_within HS0 HS1).
Qed.

Lemma cset_msg_ioD : forall st v,
  cs_input (cset_msg st v) = cs_input st /\ cs_out_rev (cset_msg st v) = cs_out_rev st /\ cs_avail_out (cset_msg st v) = cs_avail_out st.
Proof using . intros st v. destruct st; repeat split; reflexivity. Qed.

Lemma DI_st_msgD : forall m1 m X v a, DI m1 m X -> a = strm + 48 ->
  DI m1 (wbytes m (zw a) (Z_to_le_bytes 8 (zp_msg zp v))) (set_strm X (cset_msg (ds_strm X) v)).
Proof using HH.
  intros m1 m X v a HDI ->. pose proof HDI as (HB & HR & HS3). pose proof HR as (_ & _ & _ & Zs & _ & _ & _ & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (cset_msg_ioD (ds_strm X) v) as (E1 & E2 & E3).
  apply (DI_st_strm _ _ _ _ _ _ _ _ _ _ _ HH); [exact HDI | | exact E1 | exact E2 | rewrite E2, E3; exact Eout | rewrite E3; exact Hao | lia | cbn; lia].
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS0 & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  apply (zsl_upd_msgD m strm zp S (ds_strm X) v Zs); [lia | unfold zsl_SIZE; lia].
Qed.

Lemma cset_adler_ioD : forall st v,
  cs_input (cset_adler st v) = cs_input st /\ cs_out_rev (cset_adler st v) = cs_out_rev st /\ cs_avail_out (cset_adler st v) = cs_avail_out st.
Proof using . intros st v. destruct st; repeat split; reflexivity. Qed.

Lemma DI_st_adlerD : forall m1 m X v a, DI m1 m X -> a = strm + 96 -> 0 <= v < 2 ^ 64 ->
  DI m1 (wbytes m (zw a) (Z_to_le_bytes 8 v)) (set_strm X (cset_adler (ds_strm X) v)).
Proof using HH.
  intros m1 m X v a HDI -> Hv. pose proof HDI as (HB & HR & HS3). pose proof HR as (_ & _ & _ & Zs & _ & _ & _ & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (cset_adler_ioD (ds_strm X) v) as (E1 & E2 & E3).
  apply (DI_st_strm _ _ _ _ _ _ _ _ _ _ _ HH); [exact HDI | | exact E1 | exact E2 | rewrite E2, E3; exact Eout | rewrite E3; exact Hao | lia | cbn; lia].
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS0 & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  apply (zsl_upd_adler s6a_segs m strm zp S (ds_strm X) v Zs); [lia | unfold zsl_SIZE; lia].
Qed.

Local Ltac the_DI := match goal with H : DeflKit6a.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact H end.
Local Ltac the_AF := match goal with H : AF6a _ _ _ _ _ _ _ _ |- _ => exact H end.



(** * The callee's kit at the call: DKHA at SP with frame 0 and window Kc, DKF at Kc *)
Lemma dkha_callA : forall m1 m X (ra' : word) (Kc : Z),
  DI m1 m X -> AF m -> ret_ok ra' -> 0 < Kc -> Kc mod 16 = 0 -> Kc <= K - 256 ->
  DKHA ROM m S p zp X flush ra' SP Kc 0 /\ DKF RNG Kc S SP p zp X.
Proof using HF HL HWF.
  intros m1 m X ra' Kc HDI HAF Hret HK0 HK16 HKc.
  pose proof HDI as (HB & HR & (Ews & Ehs & Elbs)).
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & Hlens & Hpend & HagF & MS & MP & HGR0).
  pose proof HB as (_ & _ & _ & Hpb & Epbl & _).
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl.
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  pose proof (dka_al _ _ _ _ _ _ _ _ _ _ _ HA) as (Hs16 & HKK16 & _).
  unfold DEFL_FR6a in HFK. unfold HIGHMEM_LO in HHI.
  assert (HWX : DWF X).
  { constructor.
    - rewrite Ews. exact Lw.
    - rewrite Ews. exact Lp.
    - rewrite Ehs. exact Lh.
    - rewrite Elbs. exact Epbl.
    - rewrite Elbs. exact (wf_lbs _ HWF).
    - rewrite Ews. exact (DeflSlow6_1_free.wf_wsz _ HWF).
    - rewrite Ehs. exact (DeflSlow6_1_free.wf_hsz _ HWF).
    - pose proof (DeflSlow6_1_free.wf_ao _ HWF) as Hao0. lia. }
  split.
  - constructor.
    + constructor.
      * constructor.
        -- lia.
        -- unfold zr_regions. rewrite Ews, Ehs, Elbs, Eout, Ein.
           pose proof (zrh_rng _ _ _ _ _ _ _ HL) as HRG0. unfold zr_regions in HRG0.
           apply Forall_cons_iff in HRG0 as [_ HRG0]. constructor; [cbn [fst snd]; lia | exact HRG0].
        -- rewrite Ein. exact (zrh_in _ _ _ _ _ _ _ HL).
        -- exact (zrh_W _ _ _ _ _ _ _ HL).
        -- exact (zrh_HD _ _ _ _ _ _ _ HL).
        -- exact (zrh_PV _ _ _ _ _ _ _ HL).
        -- unfold ZRF. rewrite Ews, Ehs, Elbs, Eout.
           pose proof (zrh_map _ _ _ _ _ _ _ HL) as HM0. unfold ZRF in HM0. apply Forall_cons_iff in HM0 as [_ HM0].
           constructor; [cbn [fst snd]; intros x Hx; apply MF; lia|].
           eapply Forall_impl; [| exact HM0]. intros [b k] Hb x Hx. apply HGR. exact (Hb x Hx).
        -- unfold zr_regions. rewrite Ews, Ehs, Elbs, Eout, Ein.
           pose proof (zrh_apart _ _ _ _ _ _ _ HL) as HA0. unfold zr_regions in HA0.
           apply (Defl6_5_free.apart_all_shrink0 (sp - K) K); [exact HA0 | lia | lia | lia].
        -- exact HRC.
        -- intros x Hx Hi. apply (zrh_img _ _ _ _ _ _ _ HL x); [| exact Hi].
           unfold ZRF in *. rewrite Ews, Ehs, Elbs, Eout in Hx. cbn [in_franges] in Hx |- *. lia.
        -- exact (zrh_O _ _ _ _ _ _ _ HL).
        -- exact (zrh_S8 _ _ _ _ _ _ _ HL).
        -- exact (zrh_S1 _ _ _ _ _ _ _ HL).
        -- exact (zrh_strm1 _ _ _ _ _ _ _ HL).
        -- exact (zrh_strm8 _ _ _ _ _ _ _ HL).
        -- exact (zrh_HD2 _ _ _ _ _ _ _ HL).
        -- exact (zrh_PV2 _ _ _ _ _ _ _ HL).
        -- exact (zrh_PB1 _ _ _ _ _ _ _ HL).
        -- rewrite Ein; exact (zrh_I _ _ _ _ _ _ _ HL).
        -- unfold zr_regions. rewrite Ews, Ehs, Elbs, Eout, Ein.
           pose proof (zrh_band _ _ _ _ _ _ _ HL) as HB0. unfold zr_regions in HB0.
           apply Forall_cons_iff in HB0 as [HB1 HB0]. cbn [fst snd] in HB1.
           constructor; [cbn [fst snd]; unfold amem_rng in *; lia | exact HB0].
      * exact Hret.
      * unfold ZR6a, ds6a_windowA, ds6a_prevA, ds6a_headA, ds6a_pendA. rewrite Epbl.
        repeat (split; [assumption|]). exact Zo.
      * exact Hfl.
      * exact HWX.
      * exact HRD.
      * exact (dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH).
      * lia.
    + pose proof HAF as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14 & A15).
      unfold AF6a. rewrite Ews, Ehs, Elbs, Eout, Ein.
      do 8 (split; [assumption|]). split.
      * unfold StackA.stk_shz0, DEFL_FR6a in *. eapply DeflKitA6a.shz0_sub; [exact A9 | lia | lia | lia | lia].
      * repeat (split; [assumption|]). assumption.
    + split; [clear - Hs16; Z.div_mod_to_equations; lia|]. split; [exact HK16 | reflexivity].
    + exact HK0.
    + unfold HIGHMEM_LO. lia.
  - pose proof (dkf_open _ _ _ _ _ _ _ HF)
      as (FI & FK & FS & FW & FPV & FHD & FP & FZ & FO & FSw & FWw & FPVw & FHDw & FPw & FZw & FOw & FIN & FINw).
    pose proof (dkf_imgsh _ _ _ _ _ _ _ HF) as FIS.
    unfold DKF, ZRF. rewrite Ews, Ehs, Elbs, Eout, Ein.
    split; [exact FI|]. split.
    { apply Forall_cons; [cbn [fst snd]; eapply rng_sub; [exact FK | lia | lia]|].
      repeat (apply Forall_cons; [cbn [fst snd]; assumption|]). apply Forall_nil. }
    split; [cbn [tl]; repeat (apply Forall_cons; [cbn [fst snd]; assumption|]); apply Forall_nil|].
    split; [exact FIN|]. split; [exact FINw | exact FIS].
Qed.


(** * Memory merged on a range list *)
Fixpoint in_frbA (F : franges) (x : Z) : bool :=
  match F with [] => false | (lo, n) :: F' => ((lo <=? x) && (x <? lo + n)) || in_frbA F' x end.

Lemma in_frbA_iff : forall F x, in_frbA F x = true <-> in_franges F x.
Proof using .
  induction F as [|[lo n] F IH]; intros x; cbn [in_frbA in_franges].
  - split; [discriminate | intros []].
  - rewrite Bool.orb_true_iff, Bool.andb_true_iff, Z.leb_le, Z.ltb_lt, IH. tauto.
Qed.

(* b on F, a elsewhere *)
Definition mfrA (F : franges) (a b : word -> option byte) : word -> option byte :=
  fun x => if in_frbA F (bv_unsigned x) then b x else a x.

Lemma mfrA_out : forall F a b x, ~ in_franges F (bv_unsigned x) -> mfrA F a b x = a x.
Proof using .
  intros F a b x H. unfold mfrA. destruct (in_frbA F (bv_unsigned x)) eqn:E; [| reflexivity].
  exfalso. apply H. apply in_frbA_iff. exact E.
Qed.

Lemma mfrA_in : forall F a b x, in_franges F (bv_unsigned x) -> mfrA F a b x = b x.
Proof using . intros F a b x H. unfold mfrA. apply in_frbA_iff in H. rewrite H. reflexivity. Qed.

Lemma mfrA_agree : forall F a b, agree_out F a (mfrA F a b).
Proof using . intros F a b x H. exact (mfrA_out F a b x H). Qed.

(* F4 (unit-d): the fake region (fake_out) without the z_stream's bytes, clamped so that it is right whether the
   z_stream sits inside the fake area or apart from it (a negative length is an empty range) *)
Definition FSA (L : ABase.alayout) : franges :=
  [(ABase.al_fake L, Z.min strm (ABase.al_fake L + AFake_iface.FAKESZ) - ABase.al_fake L);
   (Z.max (strm + zsl_SIZE) (ABase.al_fake L),
    ABase.al_fake L + AFake_iface.FAKESZ - Z.max (strm + zsl_SIZE) (ABase.al_fake L));
   (shadow_of (ABase.al_fake L), AFake_iface.FAKESZ / 8)].

Lemma FSA_sub : forall L x, in_franges (FSA L) x -> in_franges (FrameA.fake_out L) x.
Proof using . intros L x H. unfold FSA, FrameA.fake_out in *. cbn [in_franges] in *. lia. Qed.

Lemma FSA_fake : forall L x, in_franges (FrameA.fake_out L) x -> ~ (strm <= x < strm + zsl_SIZE) -> in_franges (FSA L) x.
Proof using . intros L x H N. unfold FSA, FrameA.fake_out in *. cbn [in_franges] in *. lia. Qed.

Lemma FSA_strm : forall L x, strm <= x < strm + zsl_SIZE -> amem_rng strm zsl_SIZE -> amem_rng (ABase.al_fake L) AFake_iface.FAKESZ ->
  ~ in_franges (FSA L) x.
Proof using .
  intros L x H A1 A2 Hin. unfold FSA in Hin. cbn [in_franges] in Hin.
  destruct Hin as [Hin|[Hin|[Hin|[]]]]; try lia.
  (* x is application memory, the range is the fake area's shadow *)
  clear - Hin H A1 A2. unfold amem_rng, shadow_of, SHB, HIGHMEM_LO, AFake_iface.FAKESZ, zsl_SIZE in *.
  rewrite Z.shiftr_div_pow2 in Hin by lia. change (2 ^ 3) with 8 in Hin. Z.div_mod_to_equations. lia.
Qed.

(* F4 (unit-d): b on the fake region but a on the z_stream (which may sit in a live fake frame), a elsewhere *)
Definition mfrS (L : ABase.alayout) (a b : word -> option byte) : word -> option byte :=
  mfrA [(strm, zsl_SIZE)] (mfrA (FrameA.fake_out L) a b) a.

Lemma mfrS_strm : forall L a b x, strm <= bv_unsigned x < strm + zsl_SIZE -> mfrS L a b x = a x.
Proof using . intros L a b x H. unfold mfrS. apply mfrA_in. cbn [in_franges]. lia. Qed.

Lemma mfrS_out : forall L a b x, ~ (strm <= bv_unsigned x < strm + zsl_SIZE) ->
  mfrS L a b x = mfrA (FrameA.fake_out L) a b x.
Proof using . intros L a b x H. unfold mfrS. apply mfrA_out. cbn [in_franges]. lia. Qed.

Lemma mfrS_agree : forall L a b, agree_out (FrameA.fake_out L) a (mfrS L a b).
Proof using .
  intros L a b x H. destruct (Z_lt_le_dec (bv_unsigned x) strm) as [Lt|Ge].
  - rewrite mfrS_out by lia. exact (mfrA_out _ a b x H).
  - destruct (Z_lt_le_dec (bv_unsigned x) (strm + zsl_SIZE)) as [Lt2|Ge2].
    + exact (mfrS_strm L a b x (conj Ge Lt2)).
    + rewrite mfrS_out by lia. exact (mfrA_out _ a b x H).
Qed.

Lemma in_franges_appD : forall (F G : franges) x, in_franges (F ++ G) x <-> in_franges F x \/ in_franges G x.
Proof using . induction F as [|[lo n] F IH]; intros G x; cbn [app in_franges]; [tauto|]. rewrite IH. tauto. Qed.

(** * The fake frame apart from the kit: in LowMem / HighMem, 8-aligned, above the image, apart from every region *)
Definition FAKEA (L : ABase.alayout) (LB : list ABase.ablock) : Prop :=
  amem_rng (ABase.al_fake L) AFake_iface.FAKESZ /\ ABase.al_fake L mod 8 = 0 /\ IMG6A_HI <= ABase.al_fake L
  /\ Forall (fun r => fst r + snd r <= ABase.al_fake L \/ ABase.al_fake L + AFake_iface.FAKESZ <= fst r)
            (DeflBlkApiF6a.zr_regions_ns K S sp p zp ds)
  (* F4 (unit-d, DeflApiF6a r5 narrow): the z_stream's row apart, or inside a live fake frame of LB *)
  /\ DeflBlkApiF6a.fake_okA L LB (p_strm p, zsl_SIZE).

(* a range apart from the fake frame, in LowMem / HighMem, is apart from fake_out *)
Lemma fake_disj_regA : forall L LB a n, FAKEA L LB -> amem_rng a n ->
  (a + n <= ABase.al_fake L \/ ABase.al_fake L + AFake_iface.FAKESZ <= a) ->
  disj_franges (FrameA.fake_out L) a n.
Proof using .
  intros L LB a n (FA & F8 & FI & _) Ha Hap y Hy Hin. unfold FrameA.fake_out in Hin. cbn [in_franges] in Hin.
  unfold shadow_of in Hin. rewrite Z.shiftr_div_pow2 in Hin by lia. change (2 ^ 3) with 8 in Hin.
  unfold amem_rng, SHB, HIGHMEM_LO, AFake_iface.FAKESZ in *.
  clear - Hy Hin FA F8 Ha Hap. Z.div_mod_to_equations. lia.
Qed.

(* ... and its shadow too *)
Lemma fake_disj_shA : forall L LB P len, FAKEA L LB -> 0 <= P -> 0 < len -> P + len <= 2 ^ 47 ->
  (P + len <= ABase.al_fake L \/ ABase.al_fake L + AFake_iface.FAKESZ <= P) ->
  disj_franges (FrameA.fake_out L) (shadow_of P) (Z.of_nat (nshz P len)).
Proof using .
  intros L LB P len (FA & F8 & FI & _) HP Hl HT Hap y Hy Hin.
  assert (NE : Z.of_nat (nshz P len) = Z.shiftr (P + len - 1) 3 - Z.shiftr P 3 + 1).
  { unfold nshz. rewrite Z2Nat.id; [reflexivity|]. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    Z.div_mod_to_equations. lia. }
  rewrite NE in Hy. unfold FrameA.fake_out in Hin. cbn [in_franges] in Hin. unfold shadow_of in *.
  rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *.
  unfold amem_rng, SHB, HIGHMEM_LO, AFake_iface.FAKESZ in *.
  clear - Hy Hin FA F8 HP Hl HT Hap. Z.div_mod_to_equations. lia.
Qed.

(* rwin across a growth of the mapped bytes *)
Lemma rwin_growA : forall (m m' : word -> option byte) R n,
  rwin m R n -> (forall x, m x <> None -> m' x <> None) -> rwin m' R n.
Proof using .
  intros m m' R n (Ha & RLO & RHI & H1 & H2 & H3 & H4 & H4' & H5) G.
  split; [exact Ha|]. exists RLO, RHI. do 5 (split; [assumption|]).
  unfold ShadowWrA.shw, Mem.wr_at in *. destruct H5 as (Wh0 & Wh1 & Wh). split; [exact Wh0|]. split; [exact Wh1|].
  intros i Hi. exact (ShadowKitA.wmono_grow s6a_segs m m' G _ (Wh i Hi)).
Qed.

Lemma disj_subA : forall F a n a' n', disj_franges F a n -> a <= a' -> a' + n' <= a + n -> disj_franges F a' n'.
Proof using . intros F a n a' n' H H1 H2 x Hx. apply H. lia. Qed.

(** * The nine regions apart from fake_out, with their shadow *)
Lemma fake_regsA : forall L LB, FAKEA L LB ->
  disj_franges (FrameA.fake_out L) (sp - K) K /\ disj_franges (FrameA.fake_out L) S ds6_SIZE
  /\ disj_franges (FrameA.fake_out L) W (2 * ws) /\ disj_franges (FrameA.fake_out L) PV (2 * ws)
  /\ disj_franges (FrameA.fake_out L) HD (2 * hs) /\ disj_franges (FrameA.fake_out L) PB PBL
  /\ disj_franges (FrameA.fake_out L) OUTB (OLEN0 + AV0)
  /\ disj_franges (FrameA.fake_out L) INP (arr_len (cs_input (ds_strm ds))).
Proof using HL.
  intros L LB HFK. pose proof HFK as (_ & _ & _ & FR9 & _).
  pose proof (zrh_band _ _ _ _ _ _ _ HL) as B. unfold zr_regions in B. unfold DeflBlkApiF6a.zr_regions_ns in FR9.
  repeat match type of B with Forall _ (_ :: _) => apply Forall_cons_iff in B; destruct B as [? B] end.
  repeat match type of FR9 with Forall _ (_ :: _) => apply Forall_cons_iff in FR9; destruct FR9 as [? FR9] end.
  cbn [fst snd] in *.
  repeat split; apply (fake_disj_regA L LB); assumption.
Qed.

(* the nine apartness facts, named *)
Lemma fake_apartA : forall L LB, FAKEA L LB ->
  let a := ABase.al_fake L in let e := ABase.al_fake L + AFake_iface.FAKESZ in
  (sp - K + K <= a \/ e <= sp - K) /\ (S + ds6_SIZE <= a \/ e <= S) /\ (W + 2 * ws <= a \/ e <= W)
  /\ (PV + 2 * ws <= a \/ e <= PV) /\ (HD + 2 * hs <= a \/ e <= HD) /\ (PB + PBL <= a \/ e <= PB)
  /\ (OUTB + (OLEN0 + AV0) <= a \/ e <= OUTB)
  /\ (INP + arr_len (cs_input (ds_strm ds)) <= a \/ e <= INP).
Proof using .
  intros L LB HFK a e. pose proof HFK as (_ & _ & _ & FR9 & _). unfold DeflBlkApiF6a.zr_regions_ns in FR9.
  repeat match type of FR9 with Forall _ (_ :: _) => apply Forall_cons_iff in FR9; destruct FR9 as [? FR9] end.
  cbn [fst snd] in *. subst a e. repeat split; assumption.
Qed.

(* a sub-range of a LowMem / HighMem range *)
Lemma amem_subD : forall a n a' n', amem_rng a n -> a <= a' -> a' + n' <= a + n -> 0 <= n' -> amem_rng a' n'.
Proof using . unfold amem_rng. intros. lia. Qed.

(* fake_disj_shA from the range's band *)
Lemma fk_shD : forall L LB P len, FAKEA L LB -> amem_rng P len -> 0 < len ->
  (P + len <= ABase.al_fake L \/ ABase.al_fake L + AFake_iface.FAKESZ <= P) ->
  disj_franges (FrameA.fake_out L) (shadow_of P) (Z.of_nat (nshz P len)).
Proof using .
  intros L LB P len HFK Ha Hl Hap.
  eapply fake_disj_shA; [exact HFK | unfold amem_rng, SHB, HIGHMEM_LO in Ha; lia | exact Hl | unfold amem_rng, SHB, HIGHMEM_LO in Ha; lia | exact Hap].
Qed.

(* the image is apart from fake_out *)
Lemma fake_noimgA : forall L LB x, FAKEA L LB -> in_franges (FrameA.fake_out L) x -> ~ (IMG6A_LO <= x < IMG6A_HI).
Proof using .
  intros L LB x (FA & F8 & FI & _) Hx Hi. unfold FrameA.fake_out in Hx. cbn [in_franges] in Hx.
  unfold shadow_of in Hx. rewrite Z.shiftr_div_pow2 in Hx by lia. change (2 ^ 3) with 8 in Hx.
  unfold amem_rng, SHB, HIGHMEM_LO, IMG6A_LO, IMG6A_HI, AFake_iface.FAKESZ in *.
  clear - Hx Hi FI FA. Z.div_mod_to_equations. lia.
Qed.

(** * AF at the new anchor *)
Lemma af_fakeA : forall L LB (m m0 : word -> option byte), FAKEA L LB -> agree_out (FrameA.fake_out L) m m0 ->
  (forall x, m x <> None -> m0 x <> None) ->
  (* F4: the z_stream's shadow kept (it may sit in a live fake frame, inside fake_out) *)
  (shz0 s6a_segs m strm zsl_SIZE -> shz0 s6a_segs m0 strm zsl_SIZE) ->
  AF m -> AF m0.
Proof using HWF.
  intros L LB m m0 HFK Hag G SSH (RTC & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & TB & HI & WW & WPB & WOUT & WIN).
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (A0 & A1 & A2 & A3 & A4 & A5 & A6 & A7).
  pose proof (fake_apartA L LB HFK) as (F0 & F1 & F2 & F3 & F4 & F5 & F7 & F8). cbv zeta in F0, F1, F2, F3, F4, F5, F7, F8.
  pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK'. pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF.
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws. pose proof (DeflSlow6_1_free.wf_hsz _ HWF) as Whs.
  pose proof (DeflSlow6_1_free.wf_lbs _ HWF) as Wlbs.
  unfold AF6a. split; [exact (rt_cellsA_agree _ m m0 RTC Hag (fun x Hx => fake_noimgA L LB x HFK Hx))|].
  split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]]]]]]]].
  - eapply shz0_agree; [exact Hag | | exact H1]. eapply fk_shD; [exact HFK | exact A1 | clear - HFK; unfold ds6_SIZE; lia | exact F1].
  - eapply shz0_agree; [exact Hag | | exact H2]. eapply fk_shD; [exact HFK | exact A2 | clear - Wws; lia | exact F2].
  - eapply shz0_agree; [exact Hag | | exact H3]. eapply fk_shD; [exact HFK | exact A3 | clear - Wws; lia | exact F3].
  - eapply shz0_agree; [exact Hag | | exact H4]. eapply fk_shD; [exact HFK | exact A4 | clear - Whs; lia | exact F4].
  - eapply shz0_agree; [exact Hag | | exact H5]. eapply fk_shD; [exact HFK | exact A5 | clear - Wlbs; lia | exact F5].
  - exact (SSH H6).
  - intros P' len' HP1 HP2 Hpos.
    eapply shz_agree; [ | exact Hpos | exact Hag | | exact (H7 P' len' HP1 HP2 Hpos)];
      [clear - A7 HP1; unfold amem_rng, SHB, HIGHMEM_LO in A7; lia |].
    eapply fk_shD; [exact HFK | eapply amem_subD; [exact A7 | exact HP1 | exact HP2 | clear - Hpos; lia] | exact Hpos
                  | clear - F7 HP1 HP2 Hpos; lia].
  - eapply stk_shz0_agree; [exact Hag | | exact H8].
    eapply fk_shD; [exact HFK | eapply amem_subD; [exact A0 | clear - HFK' HKF; lia | clear - HFK' HKF; lia | clear - HFK'; lia]
                  | clear - HFK'; lia | clear - F0 HKF; lia].
  - destruct TB as (T1 & T2 & T3). pose proof HFK as (_ & _ & FI & _). unfold IMG6A_HI in FI.
    split; [|split].
    + eapply shz0_agree; [exact Hag | | exact T1].
      eapply fk_shD; [exact HFK | clear - HFK; unfold amem_rng, SHB; lia | clear - HFK; lia | left; clear - FI; lia].
    + eapply shz0_agree; [exact Hag | | exact T2].
      eapply fk_shD; [exact HFK | clear - HFK; unfold amem_rng, SHB; lia | clear - HFK; lia | left; clear - FI; lia].
    + eapply shz0_agree; [exact Hag | | exact T3].
      eapply fk_shD; [exact HFK | clear - HFK; unfold amem_rng, SHB; lia | clear - HFK; lia | left; clear - FI; lia].
  - intros P' len' HP1 HP2 Hpos.
    pose proof (WIN ltac:(clear - HP1 HP2 Hpos; lia)) as (AIN & _).
    eapply shz_agree; [ | exact Hpos | exact Hag | | exact (HI P' len' HP1 HP2 Hpos)];
      [clear - AIN HP1; unfold amem_rng, SHB, HIGHMEM_LO in AIN; lia |].
    eapply fk_shD; [exact HFK | eapply amem_subD; [exact AIN | exact HP1 | clear - HP2; lia | clear - Hpos; lia]
                  | exact Hpos | clear - F8 HP1 HP2 Hpos; lia].
  - exact (rwin_growA m m0 _ _ WW G).
  - exact (rwin_growA m m0 _ _ WPB G).
  - exact (rwin_growA m m0 _ _ WOUT G).
  - intros Hl. exact (rwin_growA m m0 _ _ (WIN Hl) G).
Qed.

(** * The kit at the new anchor m0 *)
Lemma dkha_fakeA : forall L LB m0, FAKEA L LB -> agree_out (FrameA.fake_out L) mem m0 ->
  (forall x, mem x <> None -> m0 x <> None) -> rod6a m0 ->
  (* F4: the z_stream's bytes and shadow kept (it may sit in a live fake frame, inside fake_out) *)
  (forall x : word, strm <= bv_unsigned x < strm + zsl_SIZE -> m0 x = mem x) ->
  (shz0 s6a_segs mem strm zsl_SIZE -> shz0 s6a_segs m0 strm zsl_SIZE) ->
  DKHA ROM m0 S p zp ds flush ra sp K FR.
Proof using HL HWF.
  intros L LB m0 HFK Hag G Hrod SBY SSH.
  pose proof (fake_regsA L LB HFK) as (D0 & D1 & D2 & D3 & D4 & D5 & D7 & D8).
  assert (AGS : agree_out [(0, strm); (strm + zsl_SIZE, 2 ^ 64 - (strm + zsl_SIZE))] mem m0).
  { intros x Hx. apply SBY. cbn [in_franges] in Hx. pose proof (bv_unsigned_in_range _ x) as R.
    unfold bv_modulus in R. cbn [Z.of_N] in R. lia. }
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof HA as [[HL0 Hret Hzr Hfl Hwf Hrom Hroml HK] Haf Hal Hfr Hhi].
  pose proof (DeflSlow6_1_free.wf_wlen _ HWF) as Lw. pose proof (DeflSlow6_1_free.wf_plen _ HWF) as Lp.
  pose proof (DeflSlow6_1_free.wf_hlen _ HWF) as Lh. pose proof (DeflSlow6_1_free.wf_blen _ HWF) as Lb. pose proof (DeflSlow6_1_free.wf_ao _ HWF) as Wao.
  constructor.
  - constructor.
    + destruct HL0; constructor; try assumption.
      eapply Forall_impl; [| eassumption]. intros [b k] Hb x Hx. apply G. exact (Hb x Hx).
    + exact Hret.
    + pose proof Hzr as (Zsc & Zar & Ztl & ZwA & ZpA & ZhA & ZbA & Zzs & Zzi & Zzo).
      unfold ZR6a, ds6a_windowA, ds6a_prevA, ds6a_headA, ds6a_pendA, zsl_outA6a in *.
      unfold ds6_SIZE in D1. unfold zsl_SIZE in Hstrm.
      split; [eapply dsl_scalars_agree; [exact Zsc | exact Hag | unfold dsl_SIZE; exact D1 | lia | unfold dsl_SIZE; lia]|].
      split; [eapply dsl_arrays_agree6a; [exact Zar | exact Hag | exact D1 | lia | lia]|].
      split; [exact Ztl|].
      split; [eapply cells_agree_out; [exact Hag | eapply disj_subA; [exact D2 | lia | rewrite Lw; lia] | cbn; lia | lia
                                      | rewrite Lw; lia | exact ZwA]|].
      split; [eapply cells_agree_out; [exact Hag | eapply disj_subA; [exact D3 | lia | rewrite Lp; lia] | cbn; lia | lia
                                      | rewrite Lp; lia | exact ZpA]|].
      split; [eapply cells_agree_out; [exact Hag | eapply disj_subA; [exact D4 | lia | rewrite Lh; lia] | cbn; lia | lia
                                      | rewrite Lh; lia | exact ZhA]|].
      split; [eapply cells_agree_out; [exact Hag | eapply disj_subA; [exact D5 | lia | rewrite Lb; lia] | cbn; lia | lia
                                      | rewrite Lb; lia | exact ZbA]|].
      split; [eapply zsl_scalars_agree; [exact Zzs | exact AGS | intros y Hy Hin; cbn [in_franges] in Hin;
                                          unfold zsl_SIZE in *; lia | lia | unfold zsl_SIZE; lia]|].
      split; [eapply zsl_input_agree; [exact Zzi | exact Hag | exact D8 | lia | lia]|].
      eapply cells_agree_out; [exact Hag | eapply disj_subA; [exact D7 | lia | lia] | cbn; lia | lia | lia | exact Zzo].
    + exact Hfl.
    + exact Hwf.
    + exact ((proj1 Hroml) mem m0 Hrom (fun x Hx => Hag x (fun Hin => fake_noimgA L LB _ HFK Hin Hx))).
    + exact Hroml.
    + exact HK.
  - exact (af_fakeA L LB mem m0 HFK Hag G SSH Haf).
  - exact Hal.
  - exact Hfr.
  - exact Hhi.
Qed.

(** * DI at the new anchor after the call: m1 and the anchor take the call's bytes on fake_out *)
Lemma di_fakeA : forall L LB Kc m1 m m' X X',
  FAKEA L LB -> DI m1 m X -> 0 < Kc -> Kc <= K - 256 ->
  ZR6a m' S p zp X' -> rod6a m' -> ROM m' -> (forall x, m x <> None -> m' x <> None) -> lzk X X' ->
  agree_out (ZRFo Kc S SP p zp X (Z.of_nat (length (cs_out_rev (ds_strm X')))) ++ FrameA.fake_out L) m m' ->
  agree_out (FrameA.fake_out L) mem (mfrS L mem m')
  /\ (forall x, mem x <> None -> mfrS L mem m' x <> None)
  /\ rod6a (mfrS L mem m')
  /\ DeflKit6a.DI ROM (mfrS L mem m') S p zp ds sp K FR (mfrS L m1 m') m' X'.
Proof using HL.
  intros L LB Kc m1 m m' X X' HFK HDI HK0 HKc HZ' Hrod' HROM' Hgr Hk Hag.
  pose proof HDI as (HB & HR & (Ews & Ehs & Elbs)).
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & Hlens & Hpend & HagF & MS & MP & HGR0).
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK'. unfold DEFL_FR6a in HFK'.
  destruct Hk as (Kws & Khs & Klbs & Kwl & Kpl & Khl & Kbl & Kin & Kout & Kao & Kol).
  rewrite Ews in Kws, Kwl, Kpl. rewrite Ehs in Khs, Khl. rewrite Elbs in Klbs, Kbl. rewrite Ein in Kin.
  rewrite Eout in Kout.
  pose proof (zrh_rod _ _ _ _ _ _ _ HL) as Hrod0.
  set (olen' := Z.of_nat (length (cs_out_rev (ds_strm X')))) in *.
  assert (HFd : forall x, in_franges (ZRFo Kc S SP p zp X olen') x -> in_franges (DeflKit6a.Fd S p zp ds sp K) x).
  { intros x Hx. unfold ZRFo, DeflKit6a.Fd, ZRF in *. rewrite Ews, Ehs, Elbs in Hx. cbn [in_franges] in *. lia. }
  assert (HFo : forall x, in_franges (ZRFo Kc S SP p zp X olen') x -> in_franges (DeflKit6a.GDo S p zp ds sp K FR (ds_strm X')) x).
  { intros x Hx. unfold ZRFo, DeflKit6a.GDo, DEFL_FR6a in *. rewrite Ews, Ehs, Elbs in Hx. subst olen'.
    cbn [in_franges] in *. lia. }
  assert (HGm : forall x, in_franges (DeflKit6a.GDo S p zp ds sp K FR (ds_strm X)) x ->
                          in_franges (DeflKit6a.GDo S p zp ds sp K FR (ds_strm X')) x).
  { intros x Hx. unfold DeflKit6a.GDo in *. cbn [in_franges] in *. lia. }
  assert (NOT : forall x : word, ~ in_franges (ZRFo Kc S SP p zp X olen') (bv_unsigned x) ->
                  in_frbA (FrameA.fake_out L) (bv_unsigned x) = false -> m' x = m x).
  { intros x H1 H2. apply Hag. intros Hin. apply in_franges_appD in Hin as [Hin|Hin]; [exact (H1 Hin)|].
    apply in_frbA_iff in Hin. rewrite Hin in H2. discriminate. }
  assert (G1 : forall x, mfrS L mem m' x <> None -> m' x <> None).
  { intros x Hx. unfold mfrS, mfrA in Hx. destruct (in_frbA [(strm, zsl_SIZE)] _); [apply Hgr, HGR0, Hx|].
    destruct (in_frbA _ _); [exact Hx | apply Hgr, HGR0, Hx]. }
  split; [apply mfrS_agree|].
  split; [intros x Hx; unfold mfrS, mfrA; destruct (in_frbA [(strm, zsl_SIZE)] _); [exact Hx|];
          destruct (in_frbA _ _); [apply Hgr, HGR0, Hx | exact Hx]|].
  split.
  { unfold rod6a, trees_rod_clear6a, trees_rod_clear, rom_clear in *.
    destruct Hrod0 as [R1 R2]. destruct Hrod' as [R1' R2'].
    split; intros x Hx; unfold mfrS, mfrA.
    - destruct (in_frbA [(strm, zsl_SIZE)] (bv_unsigned x)); [apply R1; exact Hx|].
      destruct (in_frbA (FrameA.fake_out L) (bv_unsigned x)); [apply R1' | apply R1]; exact Hx.
    - destruct (in_frbA [(strm, zsl_SIZE)] (bv_unsigned x)); [apply R2; exact Hx|].
      destruct (in_frbA (FrameA.fake_out L) (bv_unsigned x)); [apply R2' | apply R2]; exact Hx. }
  pose proof HZ' as (Zsc' & Zar' & Ztl' & ZwA' & ZpA' & ZhA' & ZbA' & Zzs' & Zzi' & Zzo').
  unfold ds6a_windowA, ds6a_prevA, ds6a_headA, ds6a_pendA in ZwA', ZpA', ZhA', ZbA'. rewrite Kbl in ZbA'.
  unfold DeflKit6a.DI. split; [|split].
  - unfold BR. split; [exact Zsc'|]. split; [exact Zar'|]. split; [exact Ztl'|]. split; [exact ZbA'|].
    split; [exact Kbl|].
    split.
    { intros x Hx.
      rewrite mfrS_out by (intros HSt; apply Hx; unfold DeflKit6a.Fd, ZRF; cbn [in_franges]; lia).
      unfold mfrA. destruct (in_frbA (FrameA.fake_out L) (bv_unsigned x)) eqn:E; [reflexivity|].
      rewrite (NOT x (fun Hin => Hx (HFd _ Hin)) E). exact (HagF x Hx). }
    split; [intros x Hx; apply Hgr; apply MS; exact Hx|]. split; [intros x Hx; apply Hgr; apply MP; exact Hx|].
    exact G1.
  - unfold DeflKit6a.RZ. split; [exact ZwA'|]. split; [exact ZpA'|]. split; [exact ZhA'|].
    split; [exact Zzs'|]. split; [exact Zzi'|]. split; [exact Zzo'|].
    split.
    + unfold DeflKit6a.RZmisc. split; [exact Hrod'|]. split; [exact HROM'|].
      split.
      { intros x Hx.
        rewrite mfrS_out by (intros HSt; apply Hx; unfold DeflKit6a.GDo; cbn [in_franges]; lia).
        unfold mfrA. destruct (in_frbA (FrameA.fake_out L) (bv_unsigned x)) eqn:E; [reflexivity|].
        rewrite (NOT x (fun Hin => Hx (HFo _ Hin)) E). exact (HAG x (fun Hin => Hx (HGm _ Hin))). }
      split; [intros x Hx; apply Hgr; apply MF; exact Hx | exact G1].
    + unfold DeflKit6a.CST. subst olen'. split; [exact Kwl|]. split; [exact Kpl|]. split; [exact Khl|].
      split; [rewrite Kin; reflexivity|]. split; [exact Kout|]. split; [exact Kao | lia].
  - split; [exact Kws|]. split; [exact Khs | exact Klbs].
Qed.

Lemma disj_appD : forall F G a n, disj_franges F a n -> disj_franges G a n -> disj_franges (F ++ G) a n.
Proof using . intros F G a n D1 D2 x Hx Hin. apply in_franges_appD in Hin as [Hin|Hin]; [exact (D1 x Hx Hin) | exact (D2 x Hx Hin)]. Qed.

(* the callee's write set lies in LowMem / HighMem *)
Lemma zrfo_nogapA : forall Kc X olen', 0 < Kc -> Kc <= K - 256 -> 0 <= olen' <= OLEN0 + AV0 ->
  ds_w_size X = ws -> ds_hash_size X = hs -> ds_lit_bufsize X = lbs ->
  forall x, in_franges (ZRFo Kc S SP p zp X olen') x -> x < SHB \/ HIGHMEM_LO <= x.
Proof using HA.
  intros Kc X olen' HK0 HKc Ho Ews Ehs Elbs x Hx.
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (A0 & A1 & A2 & A3 & A4 & A5 & A6 & A7).
  unfold ZRFo in Hx. rewrite Ews, Ehs, Elbs in Hx. cbn [in_franges] in Hx.
  unfold amem_rng, SHB, HIGHMEM_LO, ds6_SIZE, zsl_SIZE in *.
  destruct Hx as [Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[]]]]]]]]];
    [clear - Hx A0 HK0 HKc | clear - Hx A1 | clear - Hx A2 | clear - Hx A3 | clear - Hx A4 | clear - Hx A5 | clear - Hx A6
    | clear - Hx A7 Ho]; lia.
Qed.

(** * AF of deflate's frame after the call: the callee's AF, and the stack's shadow below its window from before *)
Lemma af_backA : forall L LB Kc m m' X olen',
  FAKEA L LB -> AF m -> AF6a S p zp X SP Kc 0 m' ->
  ds_w_size X = ws -> ds_hash_size X = hs -> ds_lit_bufsize X = lbs ->
  cs_input (ds_strm X) = cs_input (ds_strm ds) ->
  Z.of_nat (length (cs_out_rev (ds_strm X))) + cs_avail_out (ds_strm X) = OLEN0 + AV0 ->
  0 < Kc -> Kc mod 16 = 0 -> Kc <= K - 256 -> 0 <= olen' <= OLEN0 + AV0 ->
  agree_out (ZRFo Kc S SP p zp X olen' ++ FrameA.fake_out L) m m' ->
  AF m'.
Proof using HA.
  intros L LB Kc m m' X olen' HFK HAF HAF' Ews Ehs Elbs Ein Eout HK0 HK16 HKc Ho Hag.
  pose proof HAF as (_ & _ & _ & _ & _ & _ & _ & _ & H8 & _).
  pose proof HAF' as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11 & B12 & B13 & B14 & B15).
  rewrite Ews in B3, B4, B12. rewrite Ehs in B5. rewrite Elbs in B6, B13. rewrite Eout in B8, B14. rewrite Ein in B11, B15.
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI. pose proof (dka_al _ _ _ _ _ _ _ _ _ _ _ HA) as (Hs16 & HKK16 & _).
  pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFR. unfold DEFL_FR6a in HFR. unfold HIGHMEM_LO in HHI.
  pose proof (fake_apartA L LB HFK) as (F0 & _). cbv zeta in F0.
  unfold AF6a. do 8 (split; [assumption|]). split; [| repeat (split; [assumption|]); assumption].
  unfold StackA.stk_shz0, DEFL_FR6a in *. replace (sp - 256 - (K - 256)) with (sp - K) by lia.
  replace (SP - 0 - (Kc - 0)) with (sp - 256 - Kc) in B9 by lia. replace (Kc - 0) with Kc in B9 by lia.
  replace (sp - 256 - (K - 256)) with (sp - K) in H8 by lia.
  destruct (Z.eq_dec Kc (K - 256)) as [EK|NK].
  - replace (sp - 256 - Kc) with (sp - K) in B9 by lia. rewrite <- EK. exact B9.
  - assert (HZ1 : shz0 s6a_segs m (sp - K) (K - 256 - Kc))
      by (eapply DeflKitA6a.shz0_sub; [exact H8 | lia | lia | lia | lia]).
    assert (HZ1' : shz0 s6a_segs m' (sp - K) (K - 256 - Kc)).
    { eapply shz0_agree; [exact Hag | | exact HZ1]. apply disj_appD.
      - apply DeflKitA6a.nogap_apart_shadow; [exact (zrfo_nogapA Kc X olen' HK0 HKc Ho Ews Ehs Elbs) | lia | lia | lia].
      - eapply fake_disj_shA; [exact HFK | lia | lia | lia | lia]. }
    replace (K - 256) with ((K - 256 - Kc) + Kc) by lia.
    apply ShadowKitA.shz0_app; [lia | lia | lia | clear - Hs16 HKK16; Z.div_mod_to_equations; lia
                               | replace (sp - K + (K - 256 - Kc)) with (sp - 256 - Kc) by lia;
                                 clear - Hs16 HK16; Z.div_mod_to_equations; lia
                               | lia | exact HZ1'
                               | replace (sp - K + (K - 256 - Kc)) with (sp - 256 - Kc) by lia; exact B9].
Qed.

(** * deflate()'s frame [SP, sp) is not in the callee's write set *)
Lemma frame_keepA : forall L LB Kc m m' X olen',
  FAKEA L LB -> 0 < Kc -> Kc <= K - 256 -> 0 <= olen' <= OLEN0 + AV0 ->
  ds_w_size X = ws -> ds_hash_size X = hs -> ds_lit_bufsize X = lbs ->
  agree_out (ZRFo Kc S SP p zp X olen' ++ FrameA.fake_out L) m m' ->
  forall x : word, SP <= bv_unsigned x < sp -> m' x = m x.
Proof using HL.
  intros L LB Kc m m' X olen' HFK HK0 HKc Ho Ews Ehs Elbs Hag x Hx. apply Hag. intros Hin.
  apply in_franges_appD in Hin as [Hin|Hin].
  - unfold ZRFo in Hin. rewrite Ews, Ehs, Elbs in Hin. cbn [in_franges] in Hin.
    apartF 0%nat 1%nat A01. apartF 0%nat 2%nat A02. apartF 0%nat 3%nat A03. apartF 0%nat 4%nat A04.
    apartF 0%nat 5%nat A05. apartF 0%nat 6%nat A06. apartF 0%nat 7%nat A07.
    pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFR. unfold DEFL_FR6a in HFR. unfold ds6_SIZE, zsl_SIZE in *.
    destruct Hin as [H|[H|[H|[H|[H|[H|[H|[H|[]]]]]]]]];
      [clear - H Hx | clear - H Hx A01 HFR | clear - H Hx A02 HFR | clear - H Hx A03 HFR | clear - H Hx A04 HFR
      | clear - H Hx A05 HFR | clear - H Hx A06 HFR | clear - H Hx A07 HFR Ho]; lia.
  - pose proof (fake_regsA L LB HFK) as (D0 & _). pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFR.
    unfold DEFL_FR6a in HFR. exact (D0 (bv_unsigned x) ltac:(lia) Hin).
Qed.

(** DeflStgA r2's (f): the re-anchored memory keeps the live blocks of LB outside deflate()'s frame, when the call
    keeps them outside its own non-fake writes: the fake region lies apart from every region DI or the call writes *)
Lemma keep_mfrA : forall L Kc (LB : list ABase.ablock) m1 m m' X olen',
  FAKEA L LB -> DI m1 m X -> 0 < Kc -> Kc <= K - 256 -> 0 <= olen' <= OLEN0 + AV0 ->
  FrameA.fk_keep_out (ZRFo Kc S SP p zp X olen') LB m m' ->
  FrameA.fk_keep_out [(SP, 256)] LB m1 (mfrS L m1 m').
Proof using HL.
  intros L Kc LB m1 m m' X olen' HFK HDI HK0 HKc Ho HKO a Ha HW HLB.
  assert (Ea : bv_unsigned (Z_to_bv 64 a) = a)
    by (rewrite Z_to_bv_unsigned; unfold bv_wrap, bv_modulus; cbn [Z.of_N]; apply Z.mod_small; lia).
  (* F4: the z_stream's bytes are m1's in mfrS *)
  destruct ((strm <=? a) && (a <? strm + zsl_SIZE))%bool eqn:EI.
  { apply Bool.andb_true_iff in EI. destruct EI as [E1 E2]. apply Z.leb_le in E1. apply Z.ltb_lt in E2.
    rewrite (mfrS_strm L m1 m' (Z_to_bv 64 a)) by (rewrite Ea; lia). reflexivity. }
  assert (NS : ~ (strm <= a < strm + zsl_SIZE)).
  { intros [E1 E2]. apply Z.leb_le in E1. apply Z.ltb_lt in E2. rewrite E1, E2 in EI. discriminate EI. }
  rewrite (mfrS_out L m1 m' (Z_to_bv 64 a)) by (rewrite Ea; exact NS).
  unfold mfrA. rewrite Ea.
  destruct (in_frbA (FrameA.fake_out L) a) eqn:E; [| reflexivity].
  apply in_frbA_iff in E.
  pose proof HDI as (_ & HR & (Ews & Ehs & Elbs)).
  pose proof HR as (_ & _ & _ & _ & _ & _ & (_ & _ & HagG & _ & _) & (_ & _ & _ & _ & Eout & Hao & _)).
  pose proof (fake_regsA L LB HFK) as (D0 & D1 & D2 & D3 & D4 & D5 & D7 & _).
  assert (FR352 : DEFL_FR6a = 256) by reflexivity.
  rewrite (HKO a Ha); [| | exact HLB].
  - (* m a = m1 a: a lies outside DI's regions *)
    apply HagG. rewrite Ea. intros Hin. unfold DeflKit6a.GDo in Hin. cbn [in_franges] in Hin.
    destruct Hin as [H|[H|[H|[H|[H|[H|[H|[H|[]]]]]]]]];
      [ exact (D0 a ltac:(lia) E) | exact (D1 a H E) | exact (D2 a H E) | exact (D3 a H E) | exact (D4 a H E)
      | exact (D5 a H E) | exact (NS H) | exact (D7 a ltac:(lia) E) ].
  - (* a lies outside the call's non-fake writes *)
    intros Hin. unfold ZRFo in Hin. rewrite Ews, Ehs, Elbs in Hin. cbn [in_franges] in Hin.
    destruct Hin as [H|[H|[H|[H|[H|[H|[H|[H|[]]]]]]]]];
      [ exact (D0 a ltac:(lia) E) | exact (D1 a H E) | exact (D2 a H E) | exact (D3 a H E) | exact (D4 a H E)
      | exact (D5 a H E) | exact (NS H) | exact (D7 a ltac:(lia) E) ].
Qed.

(** r4 W3: the callee's stack window's shadow inside deflate()'s window's *)
Lemma shrng_sub9 : forall RNG0 (a K0 a' K' : Z), rng RNG0 (shadow_of a) (Z.of_nat (nshz a K0)) ->
  0 <= a -> a <= a' -> a' + K' <= a + K0 -> 0 < K' ->
  rng RNG0 (shadow_of a') (Z.of_nat (nshz a' K')).
Proof using .
  intros RNG0 a K0 a' K' H H0 H1 H2 H3. eapply rng_sub; [exact H | ..]; unfold shadow_of, nshz;
    rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; rewrite ?Z2Nat.id by (Z.div_mod_to_equations; lia);
    Z.div_mod_to_equations; lia.
Qed.

(** * The lz call: the contract at the call, then the re-anchor *)
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
Variable AHEAPa : ABase.alayout -> footprint -> AsanCtrl.astate -> list ABase.ablock -> (word -> option byte) -> Prop.
Hypothesis SMALLOC : BtFrameFk6a.stack_malloc_run6aPFk AHEAPa 1.
Hypothesis FREL : FrameA.fake_release_a AHEAPa.

(* F4 (unit-d): the z_stream's shadow at the re-anchor mfrS L mem m': mem's when the z_stream lies apart from the fake
   area; when it sits in a live fake frame of LB, its shadow is inside fake_out, the anchor takes m''s there, and m'
   keeps the live frame's shadow (the call's fk_keep_out shadow clause, at the granule start as witness) *)
Lemma ssh_anchorA : forall L LB (W : franges) (m m' : word -> option byte),
  FAKEA L LB -> amem_rng strm zsl_SIZE ->
  (forall y, shadow_of strm <= y < shadow_of strm + Z.of_nat (nshz strm zsl_SIZE) -> ~ in_franges W y) ->
  FrameA.fk_keep_out W LB m m' -> shz0 s6a_segs m strm zsl_SIZE ->
  shz0 s6a_segs mem strm zsl_SIZE -> shz0 s6a_segs (mfrS L mem m') strm zsl_SIZE.
Proof using .
  intros L LB W m m' HFK SAM HWS HKO SZm SZmem.
  pose proof HFK as (FA & F8 & FI & _ & FOK).
  unfold DeflBlkApiF6a.fake_okA in FOK. cbn [fst snd] in FOK.
  destruct FOK as [AP|[AP|(c & A & n & Hc & A64 & N64 & AL & AH & S1 & S2)]].
  - eapply (shz0_agree _ (FrameA.fake_out L) mem); [apply mfrS_agree | | exact SZmem].
    eapply fake_disj_shA; [exact HFK | unfold amem_rng, SHB, HIGHMEM_LO in SAM; lia | unfold zsl_SIZE; lia
                          | unfold amem_rng, SHB, HIGHMEM_LO in SAM; lia | left; exact AP].
  - eapply (shz0_agree _ (FrameA.fake_out L) mem); [apply mfrS_agree | | exact SZmem].
    eapply fake_disj_shA; [exact HFK | unfold amem_rng, SHB, HIGHMEM_LO in SAM; lia | unfold zsl_SIZE; lia
                          | unfold amem_rng, SHB, HIGHMEM_LO in SAM; lia | right; exact AP].
  - set (sh := shadow_of strm) in *. set (ln := Z.of_nat (nshz strm zsl_SIZE)) in *.
    eapply (shz0_agree _ [(0, sh); (sh + ln, 2 ^ 64 - (sh + ln))] m);
      [| intros y Hy Hin; cbn [in_franges] in Hin; lia | exact SZm].
    intros x Hx. cbn [in_franges] in Hx. pose proof (bv_unsigned_in_range _ x) as R.
    unfold bv_modulus in R. cbn [Z.of_N] in R.
    assert (Hx' : sh <= bv_unsigned x < sh + ln) by lia.
    set (a := bv_unsigned x) in *.
    assert (NE : ln = Z.shiftr (strm + zsl_SIZE - 1) 3 - Z.shiftr strm 3 + 1).
    { subst ln. unfold nshz. rewrite Z2Nat.id; [reflexivity|]. unfold amem_rng in SAM. unfold zsl_SIZE in *.
      rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    set (a' := 8 * (a - SHB)).
    assert (ARITH : A <= a' < A + n /\ shadow_of a' = a /\ ~ (strm <= a < strm + zsl_SIZE)
                    /\ shadow_of (ABase.al_fake L) <= a < shadow_of (ABase.al_fake L) + AFake_iface.FAKESZ / 8).
    { subst a' sh. rewrite NE in Hx'. clear - Hx' A64 N64 AL AH S1 S2 SAM F8 FA.
      unfold shadow_of, amem_rng, SHB, HIGHMEM_LO, AFake_iface.FAKESZ, zsl_SIZE in *.
      rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *. Z.div_mod_to_equations. lia. }
    destruct ARITH as (W1 & W2 & W3 & W4).
    rewrite (mfrS_out L mem m' x W3).
    rewrite (mfrA_in (FrameA.fake_out L) mem m' x) by (unfold FrameA.fake_out; cbn [in_franges]; right; left; exact W4).
    rewrite <- (zw_u x). change (zw (bv_unsigned x)) with (Z_to_bv 64 a).
    apply (HKO a ltac:(lia) (HWS a Hx')). right. exists a'. split; [| symmetry; exact W2].
    exists c, A, n. split; [exact Hc| exact W1].
Qed.

Lemma call_lzA : forall (entry Kc : Z) (f : deflate_state -> Z -> deflate_state * block_state)
    (SAFE : deflate_state -> Z -> Prop) (ra' : word) (L : ABase.alayout) (st : AsanCtrl.astate) (LB : list ABase.ablock)
    (regs : bvmap 5 word) m1 m X,
  DeflBlkApiF6a.lz_contract6aF AHEAPa ROM entry Kc f SAFE ->
  0 < Kc -> Kc mod 16 = 0 -> Kc <= K - 256 -> ret_ok ra' ->
  FAKEA L LB -> DI m1 m X -> AF m -> SAFE X flush ->
  TreesApiF6a.trees_tab_shz m -> DeflPremA.relro_noneA m -> ShadowWrA.stk_shw s6a_segs m SP Kc ->
  AHEAPa L RNG st LB m -> AFake_iface.afake_rng L RNG ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP + 4096 + K <= sp -> sp <= ABase.al_top L ->
  DeflBlkApiF6a.lz_apart_fake L LB S p zp ds -> DeflBlkApiF6a.lz_live LB S p zp ds ->
  getr regs 4 = zw RTlsA.RATP_A -> getr regs 10 = zw S -> getr regs 11 = zw flush -> getr regs 2 = zw SP ->
  getr regs 1 = ra' ->
  (* lz_contract6aF r4's W1 (r3's (a)): the state's own window at the call *)
  DeflKitA6a.rwin m S dsl_SIZE ->
  (* r4's W2 (the input apart from the fake region, at the call's ds), W3 (deflate()'s stack window's shadow in the
     footprint), W4 (the trees tables left to the image, at the call), W5 (the fake region's geometry) *)
  (INP + arr_len (cs_input (ds_strm ds)) <= ABase.al_fake L \/ ABase.al_fake L + AFake_iface.FAKESZ <= INP) ->
  rng RNG (shadow_of (sp - K)) (Z.of_nat (nshz (sp - K) K)) ->
  TreesRodA6a.trees_rod_clearA m -> AFake_iface.afake_geom L ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs (zw entry) m s6a_rom) (mkst R ra' m' s6a_rom)
    /\ getr R 10 = zw (bs_code (snd (f X flush))) /\ getr R 2 = zw SP
    /\ (forall r : reg, reg_in r LZ_CLOB = false -> getr R r = getr regs r)
    /\ agree_out ((SP, 256) :: FrameA.fake_out L) m1 (mfrS L m1 m')
    /\ agree_out (FrameA.fake_out L) mem (mfrS L mem m')
    /\ (forall x, mem x <> None -> mfrS L mem m' x <> None)
    /\ DKHA ROM (mfrS L mem m') S p zp ds flush ra sp K FR
    /\ DeflKit6a.DI ROM (mfrS L mem m') S p zp ds sp K FR (mfrS L m1 m') m'
         (fst (f X flush))
    /\ AF m' /\ AHEAPa L RNG st LB m'
    /\ (forall x : word, SP <= bv_unsigned x < sp -> m' x = m x)
    (* r4: the call's item (f), the live blocks kept outside its non-fake writes *)
    /\ FrameA.fk_keep_out (ZRFo Kc S SP p zp X (Z.of_nat (length (cs_out_rev (ds_strm (fst (f X flush)))))))
                          LB m m'
    (* DeflStgA r2's (f): so the re-anchored memory keeps the live blocks outside deflate()'s frame *)
    /\ FrameA.fk_keep_out [(SP, 256)] LB m1 (mfrS L m1 m').
Proof using FREL HF HL HWF SMALLOC.
  intros entry Kc f SAFE ra' L st LB regs m1 m X LZ HK0 HK16 HKc Hret HFK HDI HAF HSAFE HTT HRO HSW HHEAP HAFR
         HATOP HTOP HLAF HLIVE P4 P10 P11 P2 P1 HRWS HW2 HW3 HW4 HW5.
  pose proof HDI as (HB & HR & (Ews & Ehs & Elbs)).
  pose proof HR as (_ & _ & _ & _ & _ & _ & _ & (Lw & Lp & Lh & Ein & Eout & Hao & Hol)).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _).
  destruct (dkha_callA m1 m X ra' Kc HDI HAF Hret HK0 HK16 HKc) as (HAc & HFc).
  assert (HLAF' : DeflBlkApiF6a.lz_apart_fake L LB S p zp X).
  { unfold DeflBlkApiF6a.lz_apart_fake, DeflBlkApiF6a.lz_wregions_ns in *. rewrite Ews, Ehs, Elbs, Eout. exact HLAF. }
  assert (HLIVE' : DeflBlkApiF6a.lz_live LB S p zp X).
  { destruct HLIVE as [HLV LBA]. split; [|exact LBA].
    unfold DeflBlkApiF6a.lz_wregions in *. rewrite Ews, Ehs, Elbs, Eout. exact HLV. }
  (* r4: W2 at the call's state (the input array is the call's), W3 on the callee's window inside deflate()'s *)
  assert (HW2' : INP + arr_len (cs_input (ds_strm X)) <= ABase.al_fake L
                 \/ ABase.al_fake L + AFake_iface.FAKESZ <= INP) by (rewrite Ein; exact HW2).
  pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_lo rc) as ALo9.
  assert (HW3' : rng RNG (shadow_of (SP - Kc)) (Z.of_nat (nshz (SP - Kc) Kc)))
    by (apply (shrng_sub9 RNG (sp - K) K); [exact HW3 | lia | lia | lia | lia]).
  destruct (LZ RNG L st LB m S p zp X flush ra' SP regs SMALLOC FREL HAc HFc HSAFE HTT HRO HSW HHEAP HAFR P4
              ltac:(lia) ltac:(lia) HLAF' HLIVE' HRWS HW2' HW3' HW4 HW5 P10 P11 P2 P1)
    as (R & m' & Hms & HZ' & HAF' & A10 & A2 & Hfr & Hag & Hrod & HROM' & Hgr & Hk & HHEAP' & HKO).
  pose proof Hk as (_ & _ & _ & _ & _ & _ & _ & _ & Kout & Kao & _).
  assert (Ho : 0 <= Z.of_nat (length (cs_out_rev (ds_strm (fst (f X flush))))) <= OLEN0 + AV0) by lia.
  destruct (di_fakeA L LB Kc m1 m m' X (fst (f X flush)) HFK HDI HK0 HKc HZ' Hrod HROM' Hgr Hk Hag)
    as (Hag0 & G0 & Hrod0 & HDI0).
  exists R, m'. split; [exact Hms|]. split; [exact A10|]. split; [exact A2|]. split; [exact Hfr|].
  split; [eapply agree_out_weaken; [apply mfrS_agree | intros x Hx; cbn [in_franges]; right; exact Hx]|].
  split; [exact Hag0|]. split; [exact G0|].
  (* F4: the z_stream's shadow at the re-anchor *)
  assert (SSH0 : shz0 s6a_segs mem strm zsl_SIZE -> shz0 s6a_segs (mfrS L mem m') strm zsl_SIZE).
  { intros SZmem.
    pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (RA0 & RA1 & RA2 & RA3 & RA4 & RA5 & RA6 & RA7).
    pose proof HAF as (_ & _ & _ & _ & _ & _ & H6 & _).
    eapply (ssh_anchorA L LB _ m m' HFK RA6); [| exact HKO | exact H6 | exact SZmem].
    intros y Hy Hin.
    assert (BAND : SHB <= y < HIGHMEM_LO).
    { clear - Hy RA6. unfold amem_rng, shadow_of, nshz, SHB, HIGHMEM_LO, zsl_SIZE in *.
      rewrite ?Z2Nat.id in Hy by (rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
      rewrite !Z.shiftr_div_pow2 in Hy by lia. change (2 ^ 3) with 8 in Hy. Z.div_mod_to_equations. lia. }
    unfold ZRFo in Hin. rewrite Ews, Ehs, Elbs in Hin. cbn [in_franges] in Hin.
    unfold amem_rng, SHB, HIGHMEM_LO in *.
    destruct Hin as [H|[H|[H|[H|[H|[H|[H|[H|[]]]]]]]]]; lia. }
  split; [exact (dkha_fakeA L LB _ HFK Hag0 G0 Hrod0 (fun x H => mfrS_strm L mem m' x H) SSH0)|].
  split; [exact HDI0|].
  split; [exact (af_backA L LB Kc m m' X _ HFK HAF HAF' Ews Ehs Elbs Ein Eout HK0 HK16 HKc Ho Hag)|].
  split; [exact HHEAP'|].
  split; [exact (frame_keepA L LB Kc m m' X _ HFK HK0 HKc Ho Ews Ehs Elbs Hag)|].
  split; [exact HKO | exact (keep_mfrA L Kc LB m1 m m' X _ HFK HDI HK0 HKc Ho HKO)].
Qed.

End Walk.
End FXG.
