(*            (shared C5               , rules                ):                             ,                 11-15 text                          (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                RETARGET (   ,           ,            ): FRi and FRis carried the 11-15 image range and image-shadow
   literals; on AU they state the placed AU DeflKitF6a's forms (DKF / dkf_open / dkf_imgsh,     ), as DflA6a_1          
   DATA CHECK: no literal here comes from image contents. decscan (          , image upper bounds included) finds no other
   decimal inside either image or its shadow; the hex literals are offsets added to the deflate function (dis-compared
   EQUAL Both vs AU,                                   ); the rest are sizes (frames, stack windows, the configuration
   table's 160 bytes), deflate_state / z_stream offsets, C constants, the shadow base and bit bounds. 0 replay lines. *)
(* b4 (seat of             ): deflate() on the both image, the block part composed, part 3 (gb_hopA, lz_stepA, gb_callA, post_callA), made by                          from the ASan text. What changes (both-patched.dis l.101910-      ): the code points (the dispatch f + 0x2504, the bstate tests f + 0x25e0, the returns f + 0x255c, + 0x2550, + 0x2584); GBK and GCK are the both eight registers and dreg_of D_TRL has six entries; DflA6a_8.gb_dispA takes SPLD and says a1 = flush; HK96 has flush_pending's 112 bytes. The other comments are the ASan text's. *)
(* reloc14 593259378621798858ae34fdfedad519 *)
(*                    (ASan deflate() G4, footprint form): the composition, part 3: the lz call from the dispatch (+0x2148) to the bstate tests (+0x2204), for whichever block function run_compress_func picks, with the re-anchor (gb_callA over each function's lz_contract6aF as an arm); and the rest after +0x2204 to D_TRL or the epilogue (post_callA). Kit: DflA6a_1's (               ). lz_contract6aF r3: GCALL carries the state's window (r3's (a)) to call_lzA. lz_contract6aF r4: GCALL carries W2 - W5 to call_lzA too. DeflStgA r2: LZPOST hands on the call's keep of LB in m1 -> m1'. *)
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
(*                 the placed ASan twin's #[local] form of this setter (                    unplaced texts take the twin's form) *)
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac symex_read_hook ::= sh_rd.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DflA6a_8. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DflA6a_9. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DflA6a_A. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DflA6a_E.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflPremA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflBlkApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameHeapA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TreesApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtFrameFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TreesRodA6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TrAlignApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FlushPendF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require RunConst.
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

(*                (proof only): FRis at a numeral type for lia, the numerals computed here by vm_compute (     no
   address literal in the text) *)
Local Ltac frisN :=
  let a := eval vm_compute in (shadow_of AddrAU.img_lo) in
  let b := eval vm_compute in (shadow_of AddrAU.img_hi - shadow_of AddrAU.img_lo) in
  constr:(FRis : rng RNG a b).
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
      | _ => let F := frisN in eapply (rng_acc_litZ _ _ _ _ _ _ F); [reflexivity | lia | div_lia0]
      end
  | |- acc_in _ (zw ?E, _) =>
      lazymatch E with
      | context [sp] => acc_by FRf
      | context [p_strm p] => acc_by FRz
      | context [p_pending_buf p] => acc_by FRp
      | context [S] => acc_by FRs
      | _ => first [acc_by FRi | let F := frisN in acc_by F]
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



Local Abbreviation GCK := (DflA6a_A.GCK S p sp).
Local Abbreviation GBR := (DflA6a_8.GBR S p flush sp).
Local Abbreviation GBK := (DflA6a_8.GBK S p sp).

(** * deflate()'s frame and spill cells across a change outside [SP, sp) *)
Lemma frame_eqD : forall (m M : word -> option byte) (regs0 : bvmap 5 word),
  (forall x : word, SP <= bv_unsigned x < sp -> M x = m x) ->
  FRMSD sp m regs0 -> SPLD S p flush sp m -> FRMSD sp M regs0 /\ SPLD S p flush sp M.
Proof using HH.
  intros m M regs0 Heq HFR HSPL.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _).
  pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK. pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  unfold DEFL_FR6a, HIGHMEM_LO in *.
  assert (Hag : agree_out [(0, SP); (sp, 2 ^ 64)] m M).
  { intros x Hx. apply Heq. cbn [in_franges] in Hx. assert (Hr : 0 <= bv_unsigned x < 2 ^ 64) by apply bv_unsigned_in_range.
    unfold DEFL_FR6a in *. lia. }
  unfold FRMSD, SPLD, DEFL_FR6a in *.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  split; repeat split;
    (eapply cell_agree_out; [exact Hag | intros x Hx Hin; cbn [in_franges] in Hin; cbn in Hx; lia | lia | lia
                            | eassumption]).
Qed.

(** * The hops (one `j`) from the stored / huff / rle returns to +0x25e0 *)
Definition dfCA7 : cfg := CFG [] [] [EVar 1%nat] [(addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x25e0))] [].

Lemma gb_hopA : forall regs m (pc : word),
  pc = ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x255c)) : word) \/ pc = ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x2550)) : word)
  \/ pc = ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x2584)) : word) ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs pc m s6a_rom) (mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x25e0)) : word) m s6a_rom)
    /\ (forall r : reg, getr R r = getr regs r).
Proof using HH.
  intros regs m pc Hpc.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & _ & _ & _ & _ & Hstrm & _).
  pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl.
  pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK. pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF.
  unfold DEFL_FR6a in *.
  destruct Hpc as [-> | [-> | ->]];
    run_cfg dfCA7 (@nil (Z * expr)) 4%nat (@nil bool) (@nil (option expr)) (@nil (nat * Z)) (@nil Z);
    (exists R; split; [exact Hms | intros r; apply Hfr; reflexivity]).
Qed.

(** * The lz call, as an arm (a window inside deflate()'s free window), from the dispatch *)
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
Variable AHEAPa : ABase.alayout -> footprint -> AsanCtrl.astate -> list ABase.ablock -> (word -> option byte) -> Prop.
Hypothesis SMALLOC : BtFrameFk6a.stack_malloc_run6aPFk AHEAPa 1.
Hypothesis FREL : FrameA.fake_release_a AHEAPa.
Variables (L : ABase.alayout) (st : AsanCtrl.astate) (LB : list ABase.ablock).
Local Abbreviation HEAP := (AHEAPa L RNG st LB).

Definition lz_armA (entry : Z) (f : deflate_state -> Z -> deflate_state * block_state) (SAFE : deflate_state -> Z -> Prop)
  : Prop :=
  exists Kc, 0 < Kc /\ Kc mod 16 = 0 /\ Kc <= K - 256 /\ DeflBlkApiF6a.lz_contract6aF AHEAPa ROM entry Kc f SAFE.

(* the facts at the call's memory every block function takes, besides its own SAFE *)
Definition GCALL (m : word -> option byte) : Prop :=
  DflA6a_9.FAKEA S p zp ds sp K L LB /\ TreesApiF6a.trees_tab_shz m /\ DeflPremA.relro_noneA m
  /\ (forall Kc, 0 < Kc <= K - 256 -> ShadowWrA.stk_shw s6a_segs m SP Kc) /\ AFake_iface.afake_rng L RNG
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP + 4096 + K <= sp /\ sp <= ABase.al_top L
  /\ DeflBlkApiF6a.lz_apart_fake L LB S p zp ds /\ DeflBlkApiF6a.lz_live LB S p zp ds
  (* lz_contract6aF r3's (a): the state's own window *)
  /\ DeflKitA6a.rwin m S dsl_SIZE
  (* lz_contract6aF r4's W2 - W5: the input apart from the fake region, deflate()'s stack window's shadow in the
     footprint, the trees tables left to the image, the fake region's geometry *)
  /\ (INP + arr_len (cs_input (ds_strm ds)) <= ABase.al_fake L \/ ABase.al_fake L + AFake_iface.FAKESZ <= INP)
  /\ rng RNG (shadow_of (sp - K)) (Z.of_nat (nshz (sp - K) K))
  /\ TreesRodA6a.trees_rod_clearA m /\ AFake_iface.afake_geom L.

(* what the call hands on at +0x2204 *)
Definition LZPOST (regs : bvmap 5 word) (regs0 : bvmap 5 word) (m1 : word -> option byte) (R : bvmap 5 word)
    (M : word -> option byte) (m1' m0 : word -> option byte) (r : deflate_state * block_state) : Prop :=
  getr R 10 = zw (bs_code (snd r)) /\ GCK R /\ getr R 3 = getr regs 3 /\ getr R 4 = getr regs 4
  /\ agree_out ((SP, 256) :: FrameA.fake_out L) m1 m1'
  (* DeflStgA r2's (f): the live blocks kept in m1 -> m1' outside deflate()'s frame *)
  /\ FrameA.fk_keep_out [(SP, 256)] LB m1 m1'
  /\ agree_out (FrameA.fake_out L) mem m0 /\ (forall x, mem x <> None -> m0 x <> None)
  /\ DKHA ROM m0 S p zp ds flush ra sp K FR
  /\ DeflKit6a.DI ROM m0 S p zp ds sp K FR m1' M (fst r)
  /\ AF M /\ FRMSD sp M regs0 /\ SPLD S p flush sp M /\ HEAP M.

(* one block function: from its entry (a0 = s, ra = the return point) to +0x2204 *)
Lemma lz_stepA : forall (entry : Z) f SAFE (regs regs0 : bvmap 5 word) m1 m X (ra' : word),
  lz_armA entry f SAFE -> SAFE X flush ->
  DI m1 m X -> AF m -> FRMSD sp m regs0 -> SPLD S p flush sp m -> HEAP m -> GCALL m ->
  GBK regs -> getr regs 11 = zw flush -> getr regs 10 = zw S -> getr regs 1 = ra' ->
  getr regs 4 = zw RTlsA.RATP_A ->
  (ra' = ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x25e0)) : word) \/ ra' = ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x255c)) : word)
   \/ ra' = ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x2550)) : word) \/ ra' = ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x2584)) : word)) ->
  exists R M m1' m0,
    mstepsF s6a_segs RNG (mkst regs (zw entry) m s6a_rom) (mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x25e0)) : word) M s6a_rom)
    /\ LZPOST regs regs0 m1 R M m1' m0 (f X flush).
Proof using FREL HF HH SMALLOC.
  intros entry f SAFE regs regs0 m1 m X ra' (Kc & K0 & K16 & KK & LZ) HSAFE HDI HAF HFR HSPL HHP
         (HFK & HTT & HRO & HSW & HAFR & HATOP & HTOP & HLAF & HLIVE & HRWS & HW2 & HW3 & HW4 & HW5) HG P11 P10 P1 P4
         Hra.
  pose proof HG as (P2 & _).
  assert (Hret : ret_ok ra') by (destruct Hra as [-> | [-> | [-> | ->]]]; apply ret_ok_even; reflexivity).
  destruct (DflA6a_9.call_lzA ROM mem S p zp ds flush ra sp RNG K HA HF AHEAPa SMALLOC FREL entry Kc f SAFE ra' L st LB
              regs m1 m X LZ K0 K16 KK Hret HFK HDI HAF HSAFE HTT HRO (HSW Kc ltac:(lia)) HHP HAFR HATOP HTOP HLAF HLIVE
              P4 P10 P11 P2 P1 HRWS HW2 HW3 HW4 HW5)
    as (R2 & m' & Hms2 & A10 & A2 & Hfr2 & Hag1 & Hag0 & G0 & HA0 & HDI0 & HAF' & HHP' & Hfeq & _ & Hkp).
  destruct (frame_eqD m m' regs0 Hfeq HFR HSPL) as (HFR' & HSPL').
  assert (HGK : GCK R2).
  { unfold GCK, DflA6a_A.GCK. destruct HG as (Q2 & Q21 & Q19 & Q8 & Q20 & Q22 & Q23 & Q24).
    repeat split; [exact A2 | rewrite (Hfr2 21%bv eq_refl); exact Q21 | rewrite (Hfr2 19%bv eq_refl); exact Q19
                  | rewrite (Hfr2 8%bv eq_refl); exact Q8 | rewrite (Hfr2 20%bv eq_refl); exact Q20
                  | rewrite (Hfr2 22%bv eq_refl); exact Q22 | rewrite (Hfr2 23%bv eq_refl); exact Q23
                  | rewrite (Hfr2 24%bv eq_refl); exact Q24]. }
  destruct Hra as [Hra|Hhop].
  - rewrite Hra in Hms2. exists R2, m', (DflA6a_9.mfrS p L m1 m'), (DflA6a_9.mfrS p L mem m').
    split; [exact Hms2|]. unfold LZPOST.
    split; [exact A10|]. split; [exact HGK|]. split; [exact (Hfr2 3%bv eq_refl)|]. split; [exact (Hfr2 4%bv eq_refl)|].
    do 9 (split; [assumption|]). assumption.
  - destruct (gb_hopA R2 m' ra' Hhop) as (R3 & Hms3 & Hfr3).
    exists R3, m', (DflA6a_9.mfrS p L m1 m'), (DflA6a_9.mfrS p L mem m').
    split; [eapply mstepsF_trans; [exact Hms2 | exact Hms3]|]. unfold LZPOST.
    split; [rewrite Hfr3; exact A10|].
    split; [unfold GCK, DflA6a_A.GCK in *; rewrite !Hfr3; exact HGK|].
    split; [rewrite Hfr3; exact (Hfr2 3%bv eq_refl)|]. split; [rewrite Hfr3; exact (Hfr2 4%bv eq_refl)|].
    do 9 (split; [assumption|]). assumption.
Qed.

(** * The dispatch and the call: +0x2148 -> +0x2204, for whichever function run_compress_func picks *)
Variables (SST SHU SRL SFA SSL : deflate_state -> Z -> Prop).
Hypothesis AST : lz_armA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored deflate_stored SST.
Hypothesis AHU : lz_armA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_huff deflate_huff SHU.
Hypothesis ARL : lz_armA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_rle deflate_rle SRL.
Hypothesis AFA : lz_armA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_fast deflate_fast SFA.
Hypothesis ASL : lz_armA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_slow deflate_slow SSL.

(* the SAFE of the function the dispatch picks (U's Defl6u_calls.strat_safe) *)
Definition strat_safeA (X : deflate_state) (f : Z) : Prop :=
  if ds_level X =? 0 then SST X f
  else if ds_strategy X =? 2 then SHU X f
  else if ds_strategy X =? 3 then SRL X f
  else if ds_level X <=? 3 then SFA X f else SSL X f.

Lemma gb_callA : forall (regs regs0 : bvmap 5 word) m1 m X,
  DI m1 m X -> AF m -> FRMSD sp m regs0 -> SPLD S p flush sp m -> HEAP m -> GCALL m -> GBR regs ->
  getr regs 4 = zw RTlsA.RATP_A -> DflA6a_8.GBD X m -> strat_safeA X flush ->
  exists R M m1' m0,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x2504)) : word) m s6a_rom)
           (mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x25e0)) : word) M s6a_rom)
    /\ LZPOST regs regs0 m1 R M m1' m0 (run_compress_func X flush).
Proof using AFA AHU ARL ASL AST FREL HF HH SMALLOC.
  intros regs regs0 m1 m X HDI HAF HFR HSPL HHP HGC HGR P4 HGBD HSS.
  destruct (DflA6a_8.gb_dispA ROM mem S p zp ds flush ra sp RNG K HA HF regs m1 m X HDI HAF HSPL HGR HGBD)
    as (R1 & Hms1 & HGK1 & D1 & D10 & D11 & Hfr1).
  (* both: the table dispatch reloads a1 = flush from the frame; gb_dispA's post says it *)
  assert (P11 : getr R1 11 = zw flush) by exact D11.
  assert (P41 : getr R1 4 = zw RTlsA.RATP_A) by (rewrite (Hfr1 4%bv eq_refl); exact P4).
  (* one case: lz_stepA from the function's entry, then the K34 facts back to regs *)
  assert (FIN : forall (entry : Z) f SAFE (ra' : word),
             lz_armA entry f SAFE -> SAFE X flush -> getr R1 1 = ra' ->
             mstepsF s6a_segs RNG (mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x2504)) : word) m s6a_rom)
                     (mkst R1 (zw entry) m s6a_rom) ->
             (ra' = ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x25e0)) : word) \/ ra' = ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x255c)) : word)
              \/ ra' = ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x2550)) : word) \/ ra' = ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x2584)) : word)) ->
             exists R M m1' m0,
               mstepsF s6a_segs RNG (mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x2504)) : word) m s6a_rom)
                      (mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x25e0)) : word) M s6a_rom)
               /\ LZPOST regs regs0 m1 R M m1' m0 (f X flush)).
  { intros entry f SAFE ra' Harm Hsafe P1 Hms Hra.
    destruct (lz_stepA entry f SAFE R1 regs0 m1 m X ra' Harm Hsafe HDI HAF HFR HSPL HHP HGC HGK1 P11 D10 P1 P41 Hra)
      as (R & M & m1' & m0 & Hms2 & (Q10 & QG & Q3 & Q4 & Qrest)).
    exists R, M, m1', m0. split; [eapply mstepsF_trans; [exact Hms | exact Hms2]|].
    split; [exact Q10|]. split; [exact QG|].
    split; [rewrite Q3; exact (Hfr1 3%bv eq_refl)|]. split; [rewrite Q4; exact (Hfr1 4%bv eq_refl) | exact Qrest]. }
  unfold DflA6a_8.gb_disp_pc, DflA6a_8.gb_disp_ra in Hms1, D1. unfold strat_safeA in HSS. unfold run_compress_func.
  unfold Z_HUFFMAN_ONLY, Z_RLE.
  destruct (Z.eq_dec (ds_level X) 0) as [V0|V0].
  - assert (E : (ds_level X =? 0) = true) by (apply Z.eqb_eq; exact V0). rewrite E in Hms1, D1, HSS |- *.
    apply (FIN _ _ _ _ AST HSS D1); [replace (zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored) with ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored) : word)
                                       by (apply bv_eq; reflexivity); exact Hms1 | right; left; reflexivity].
  - assert (E : (ds_level X =? 0) = false) by (apply Z.eqb_neq; exact V0). rewrite E in Hms1, D1, HSS |- *.
    destruct (Z.eq_dec (ds_strategy X) 2) as [T2|T2].
    + assert (E2 : (ds_strategy X =? 2) = true) by (apply Z.eqb_eq; exact T2). rewrite E2 in Hms1, D1, HSS |- *.
      apply (FIN _ _ _ _ AHU HSS D1); [replace (zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_huff) with ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_huff) : word)
                                         by (apply bv_eq; reflexivity); exact Hms1 | right; right; left; reflexivity].
    + assert (E2 : (ds_strategy X =? 2) = false) by (apply Z.eqb_neq; exact T2). rewrite E2 in Hms1, D1, HSS |- *.
      destruct (Z.eq_dec (ds_strategy X) 3) as [T3|T3].
      * assert (E3 : (ds_strategy X =? 3) = true) by (apply Z.eqb_eq; exact T3). rewrite E3 in Hms1, D1, HSS |- *.
        apply (FIN _ _ _ _ ARL HSS D1); [replace (zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_rle) with ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_rle) : word)
                                           by (apply bv_eq; reflexivity); exact Hms1 | right; right; right; reflexivity].
      * assert (E3 : (ds_strategy X =? 3) = false) by (apply Z.eqb_neq; exact T3). rewrite E3 in Hms1, D1, HSS |- *.
        destruct (Z.leb (ds_level X) 3) eqn:L3; try rewrite L3 in Hms1; try rewrite L3 in HSS.
        -- apply (FIN _ _ _ _ AFA HSS D1); [replace (zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_fast) with ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_fast) : word)
                                              by (apply bv_eq; reflexivity); exact Hms1 | left; reflexivity].
        -- apply (FIN _ _ _ _ ASL HSS D1); [replace (zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_slow) with ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_slow) : word)
                                              by (apply bv_eq; reflexivity); exact Hms1 | left; reflexivity].
Qed.

(** * After the call: +0x2204 -> D_TRL or the epilogue (the bstate tests, then block_done's tail) *)
Hypothesis TFBITS : tr_flush_bits_run6aF.
Hypothesis AMEMCPY : asan_memcpy_run6aFk.
Hypothesis TALIGN : TrAlignApi6a.tr_align_run6aF.
Hypothesis AMSET : asan_memset_run6aFk.
Variable CI : list (Z * Z).
Hypothesis HFRAME : FrameHeapA.aheap_frame_a AHEAPa CI.
Hypothesis HATOP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP + 4096 + K <= sp.
Hypothesis HLIVE : DeflBlkApiF6a.lz_live LB S p zp ds.
(* both: flush_pending's frame is 112 bytes (l.103781 add sp,sp,-112; ASan 96); the name is the citers' *)
Hypothesis HK96 : FR + 112 + 4096 <= K.

(* the stage's result after run_compress_func returned bs at X (deflate_blocks' tail) *)
Definition post_res (bs : block_state) (X : deflate_state) : deflate_state * option Z :=
  match bs with
  | block_done => DflA6a_E.fp_res (DflA6a_E.bd_stgA flush X)
  | finish_done => (set_status X 666, None)
  | _ => (DflA6a_A.gc_st bs X, Some Z_OK)
  end.

(* what the tail reads of the model *)
Definition POSTOK (bs : block_state) (X : deflate_state) : Prop :=
  0 <= cs_avail_out (ds_strm X) < 2 ^ 31
  /\ (bs = block_done ->
      (flush = 1 -> BINV PBL X /\ ds_pending (tr_align X) <= PBL)
      /\ (flush <> 1 -> flush <> 5 -> BINV PBL X /\ ds_pending (tr_stored_block X None 0 0) <= PBL)
      /\ (flush = 3 -> 0 <= ds_lookahead X < 2 ^ 31)
      /\ FlushPendF6a.fp_preA ds (DflA6a_E.bd_stgA flush X)
      /\ 0 <= cs_avail_out (ds_strm (flush_pending (DflA6a_E.bd_stgA flush X))) < 2 ^ 31).

Local Abbreviation PEND := (DflA6a_E.PEND ROM mem S p zp ds flush sp RNG K AHEAPa L st LB).

Lemma post_callA : forall (regs0 : bvmap 5 word) m1 R m X bs,
  DI m1 m X -> AF m -> FRMSD sp m regs0 -> SPLD S p flush sp m -> HEAP m -> GCK R -> getr R 10 = zw (bs_code bs) ->
  rwin m HD (2 * hs) -> POSTOK bs X ->
  PEND regs0 m1 R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x25e0)) : word) m (post_res bs X).
Proof using AMEMCPY AMSET HA HATOP HF HFRAME HK96 HLIVE TALIGN TFBITS.
  intros regs0 m1 R m X bs HDI HAF HFR HSPL HHP HG P10 HRW (Hao & Hbd).
  destruct (DflA6a_A.gc_bstA ROM mem S p zp ds flush ra sp RNG K HA HF R regs0 m1 m X bs HDI HAF HFR HSPL HG P10 Hao)
    as (R1 & M1 & Hms1 & HDI1 & HAF1 & HFR1 & HSPL1 & HG1 & C11 & C13 & C10 & Hfr1).
  pose proof (DflA6a_E.heap_stepA ROM mem S p zp ds flush ra sp RNG K HA AHEAPa L st LB CI HFRAME HATOP HLIVE
                m1 m M1 X _ HHP HDI HDI1) as HHP1.
  assert (K3 : getr R1 3 = getr R 3) by exact (Hfr1 3%bv eq_refl).
  assert (K4 : getr R1 4 = getr R 4) by exact (Hfr1 4%bv eq_refl).
  destruct bs; unfold DflA6a_A.gc_pc in Hms1; cbn [post_res].
  - (* need_more *)
    exists R1, M1. split; [exact Hms1|]. do 5 (split; [assumption|]). split; [exact K3|]. split; [exact K4|].
    destruct (C10 (or_introl eq_refl)) as (Q10 & Q2). split; [exact Q2 | exact Q10].
  - (* block_done *)
    destruct (Hbd eq_refl) as (Hta & Htsb & Hla & Hfp & Hao2).
    assert (G1 : forall x, m x <> None -> M1 x <> None).
    { intros x Hx. eapply DflA6a_E.di_growD; [exact HA | exact HDI | exact HDI1 | exact Hx]. }
    pose proof (DflA6a_9.rwin_growA m M1 HD (2 * hs) HRW G1) as HRW1.
    eapply DflA6a_E.pend_trans; [exact Hms1 | exact K3 | exact K4 |].
    pose proof (C11 (or_introl eq_refl)) as Q11. pose proof (C13 (or_introl eq_refl)) as Q13.
    eapply DflA6a_E.bd_tailA; eassumption.
  - (* finish_started *)
    exists R1, M1. split; [exact Hms1|]. do 5 (split; [assumption|]). split; [exact K3|]. split; [exact K4|].
    destruct (C10 (or_intror eq_refl)) as (Q10 & Q2). split; [exact Q2 | exact Q10].
  - (* finish_done *)
    exists R1, M1. split; [unfold dstg_pc; exact Hms1|]. do 5 (split; [assumption|]). split; [exact K3|]. split; [exact K4|].
    pose proof (C11 (or_intror eq_refl)) as Q11. pose proof (C13 (or_intror eq_refl)) as Q13.
    destruct HG1 as (Q2 & Q21 & Q19 & Q8 & _).
    unfold dregA, dreg_of. intros r v Hin. cbn [app In] in Hin.
    destruct Hin as [Hin|[Hin|[Hin|[Hin|[Hin|[Hin|[]]]]]]]; injection Hin as <- <-; assumption.
Qed.

End Walk.
End FXG.
