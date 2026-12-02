(*            (shared C5               , rules                ):                             ,                 11-15 text                          (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                RETARGET (   ,           ,            ): FRi and FRis carried the 11-15 image range and image-shadow
   literals; on AU they state the placed AU DeflKitF6a's forms (DKF / dkf_open / dkf_imgsh,     ), as DflA6a_1          
   DATA CHECK: no literal here comes from image contents. decscan (          , image upper bounds included) finds no other
   decimal inside either image or its shadow; the hex literals are offsets added to the deflate function (dis-compared
   EQUAL Both vs AU,                                   ); the rest are sizes (frames, stack windows, the configuration
   table's 160 bytes), deflate_state / z_stream offsets, C constants, the shadow base and bit bounds. 0 replay lines. *)
(* b4 (seat of             ): deflate() on the both image, block_done's tail composed at the kit's level (PEND, bd_fpA, bd_tailA), made by                          from the ASan text. What changes (both-patched.dis l.101973-      ): the code points; strm in x12; GCK's eight registers and dreg_of D_TRL's six; flush_pending's frame of 112 bytes in HK96 (ASan 96); the laid FlushPendF6a's premise 0 < next_out, given from the kit's ZRH6a; x18 = S + 5932 alone across the __asan_memset call. The other comments are the ASan text's. *)
(* reloc14 427a4b47b11fa20f1ab8abbbd8210151 *)
(*                    (ASan deflate() G4, footprint form): the composition after the lz call, part 1: what a step between two DI facts over the same m1 keeps (the memories agree outside the kit's write set GD, the later one maps what the earlier did, the heap by the frame argument, deflate()'s frame and spill cells), the end predicate PEND (the rest of the run to D_TRL or to the epilogue) with its transitivity, and the flush_pending tail from +0x27a0 (bd_fpA). Kit: DflA6a_1's (               ). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DflA6a_9. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DflA6a_A. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DflA6a_B. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DflA6a_C. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DflA6a_D.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflCallTsbF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TrAlignApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TrStoredApi6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FlushPendF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameHeapA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DStA6a_Y. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflBlkApiF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA.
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



Local Abbreviation GD := (DeflKit6a.GD S p zp ds sp K FR).
Local Abbreviation GCK := (DflA6a_A.GCK S p sp).

(** * Two DI facts over the same m1 *)
Lemma di_agreeD : forall m1 m M X X', DI m1 m X -> DI m1 M X' -> agree_out GD m M.
Proof using .
  intros m1 m M X X' HDI HDI'.
  pose proof HDI as (_ & (_ & _ & _ & _ & _ & _ & (_ & _ & HAG & _ & _) & (_ & _ & _ & _ & Eo & Ho & _)) & _).
  pose proof HDI' as (_ & (_ & _ & _ & _ & _ & _ & (_ & _ & HAG' & _ & _) & (_ & _ & _ & _ & Eo' & Ho' & _)) & _).
  intros x Hx. rewrite (HAG' x); [| intros Hin; apply Hx; exact (GDo_GD _ _ _ _ _ _ _ _ _ Hin ltac:(lia))].
  symmetry. apply HAG. intros Hin. apply Hx. exact (GDo_GD _ _ _ _ _ _ _ _ _ Hin ltac:(lia)).
Qed.

Lemma di_growD : forall m1 m M X X', DI m1 m X -> DI m1 M X' -> forall x, m x <> None -> M x <> None.
Proof using HL.
  intros m1 m M X X' HDI HDI' x Hx.
  pose proof (di_agreeD m1 m M X X' HDI HDI') as Hag.
  pose proof HDI' as (HB' & (_ & _ & _ & _ & _ & _ & (_ & _ & _ & MF' & _) & _) & _).
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB') as (_ & _ & _ & _ & _ & MS' & MP' & HGR').
  unfold mapped, dsl_SIZE in MS', MP', MF'.
  pose proof (zrh_map _ _ _ _ _ _ _ HL) as HM. unfold ZRF in HM.
  repeat match type of HM with Forall _ (_ :: _) => apply Forall_cons_iff in HM; destruct HM as [? HM] end.
  cbn [fst snd] in *. unfold mapped, ds6_SIZE, zsl_SIZE in *.
  destruct (DflA6a_9.in_frbA GD (bv_unsigned x)) eqn:E.
  - apply DflA6a_9.in_frbA_iff in E. unfold DeflKit6a.GD, DeflKit6a.Fd, ZRF in E. cbn [in_franges tl] in E.
    unfold ds6_SIZE, zsl_SIZE, DEFL_FR6a in E. pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. unfold DEFL_FR6a in HKF.
    destruct E as [Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[]]]]]]]]];
      first [ apply MF'; lia | apply MS'; lia | apply MP'; lia
            | apply HGR'; match goal with M0 : forall y : word, _ -> mem y <> None |- _ => apply M0; lia end ].
  - rewrite (Hag x); [exact Hx|]. intros Hin. apply DflA6a_9.in_frbA_iff in Hin. rewrite Hin in E. discriminate.
Qed.

(* deflate()'s frame [SP, sp) is not in GD *)
Lemma gd_frameD : forall x, in_franges GD x -> ~ (SP <= x < sp).
Proof using HH. intros x Hx. exact (out_GD _ _ _ _ _ _ _ _ _ _ _ HH x Hx). Qed.

(* deflate()'s frame and spill cells across a change outside it *)
Lemma frame_keepD : forall (m M : word -> option byte) (F : franges) (regs0 : bvmap 5 word),
  agree_out F m M -> (forall x, in_franges F x -> ~ (SP <= x < sp)) ->
  FRMSD sp m regs0 -> SPLD S p flush sp m -> FRMSD sp M regs0 /\ SPLD S p flush sp M.
Proof using HH.
  intros m M F regs0 Hag HFo HFR HSPL.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _).
  pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK. pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  unfold DEFL_FR6a, HIGHMEM_LO in *. unfold FRMSD, SPLD, DEFL_FR6a in *.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  split; repeat split;
    (eapply cell_agree_out; [exact Hag | intros x Hx Hin; apply (HFo x Hin); cbn in Hx; lia | lia | lia | eassumption]).
Qed.

Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
Hypothesis TFBITS : tr_flush_bits_run6aF.
Hypothesis AMEMCPY : asan_memcpy_run6aFk.
Variable AHEAPa : ABase.alayout -> footprint -> AsanCtrl.astate -> list ABase.ablock -> (word -> option byte) -> Prop.
Variables (L : ABase.alayout) (st : AsanCtrl.astate) (LB : list ABase.ablock) (CI : list (Z * Z)).
Hypothesis HFRAME : FrameHeapA.aheap_frame_a AHEAPa CI.
Hypothesis HATOP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP + 4096 + K <= sp.
Hypothesis HLIVE : DeflBlkApiF6a.lz_live LB S p zp ds.
(* both: flush_pending's frame is 112 bytes (l.103781 add sp,sp,-112; ASan 96); the name is the citers' *)
Hypothesis HK96 : FR + 112 + 4096 <= K.
Local Abbreviation HEAP := (AHEAPa L RNG st LB).

(** * The heap across a step between two DI facts *)
Lemma heap_stepA : forall m1 m M X X', HEAP m -> DI m1 m X -> DI m1 M X' -> HEAP M.
Proof using HATOP HFRAME HL HLIVE HWF.
  intros m1 m M X X' HHP HDI HDI'.
  pose proof (di_agreeD m1 m M X X' HDI HDI') as HagG.
  pose proof (di_growD m1 m M X X' HDI HDI') as Hgr.
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI. unfold HIGHMEM_LO in HHI.
  pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK. pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF.
  pose proof (DeflSlow6_1_free.wf_ao _ HWF) as Wao.
  assert (HagO : agree_out (ZRFo K S sp p zp ds (OLEN0 + AV0)) m M).
  { eapply agree_out_weaken; [exact HagG|].
    unfold DeflKit6a.GD, DeflKit6a.Fd, ZRF, ZRFo, DEFL_FR6a in *. cbn [in_franges tl]. intros x Hx. lia. }
  apply (HFRAME L RNG st LB m M (DStA6a_Y.lz_ivlsA (ZRFo K S sp p zp ds (OLEN0 + AV0))) HHP).
  - exact (DStA6a_Y.munch_of_agreeA _ _ _ HagO).
  - exact (ShadowKitA.wmono_grow s6a_segs m M Hgr).
  - apply (DStA6a_Y.forall_ivlsA (AMalloc_iface.aclient_range CI LB (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP + 4096))).
    apply (DStA6a_Y.lz_client_rngA CI LB K S sp p zp ds (OLEN0 + AV0)); [exact HATOP | lia | lia | exact HLIVE].
Qed.

(** * The rest of the run from a point after the call: to D_TRL or to the epilogue with the result *)
Definition PEND (regs0 : bvmap 5 word) (m1 : word -> option byte) (R0 : bvmap 5 word) (pc : word)
    (m : word -> option byte) (r : deflate_state * option Z) : Prop :=
  exists R M,
    mstepsF s6a_segs RNG (mkst R0 pc m s6a_rom)
      (mkst R (match snd r with None => dstg_pc D_TRL | Some _ => pc_epiA end) M s6a_rom)
    /\ DI m1 M (fst r) /\ AF M /\ FRMSD sp M regs0 /\ SPLD S p flush sp M /\ HEAP M
    /\ getr R 3 = getr R0 3 /\ getr R 4 = getr R0 4
    /\ match snd r with
       | None => dregA S p flush sp D_TRL (fst r) R
       | Some rc => getr R 2 = zw SP /\ getr R 10 = zw rc
       end.

Lemma pend_trans : forall regs0 m1 R0 pc0 m0 R1 pc1 m' r,
  mstepsF s6a_segs RNG (mkst R0 pc0 m0 s6a_rom) (mkst R1 pc1 m' s6a_rom) ->
  getr R1 3 = getr R0 3 -> getr R1 4 = getr R0 4 -> PEND regs0 m1 R1 pc1 m' r -> PEND regs0 m1 R0 pc0 m0 r.
Proof using .
  intros regs0 m1 R0 pc0 m0 R1 pc1 m' r Hms K3 K4 (R & M & Hms2 & HDI & HAF & HFR & HSP & HHP & K3' & K4' & Hpost).
  exists R, M. split; [eapply mstepsF_trans; [exact Hms | exact Hms2]|].
  do 5 (split; [assumption|]). split; [rewrite K3'; exact K3|]. split; [rewrite K4'; exact K4 | exact Hpost].
Qed.

(** * The flush_pending tail: +0x27f4 -> flush_pending(strm) -> +0x27fc -> D_TRL, or Z_OK with last_flush := -1 *)
Definition fp_res (X : deflate_state) : deflate_state * option Z :=
  let s := flush_pending X in
  if cs_avail_out (ds_strm s) =? 0 then (set_last_flush s (-1), Some Z_OK) else (s, None).

Lemma bd_fpA : forall (regs0 : bvmap 5 word) m1 R m X,
  DI m1 m X -> AF m -> FRMSD sp m regs0 -> SPLD S p flush sp m -> HEAP m -> GCK R -> getr R 12 = zw strm ->
  FlushPendF6a.fp_preA ds X -> 0 <= cs_avail_out (ds_strm (flush_pending X)) < 2 ^ 31 ->
  PEND regs0 m1 R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x27f4)) : word) m (fp_res X).
Proof using AMEMCPY HATOP HF HFRAME HK96 HL HLIVE HWF TFBITS.
  intros regs0 m1 R m X HDI HAF HFR HSPL HHP HG P13 Hpre Hao.
  destruct (DflA6a_B.gd_fpA ROM mem S p zp ds flush ra sp RNG K HA R m HG P13) as (R1 & Hms1 & HG1 & A10 & A1 & Hfr1).
  pose proof HG1 as (G2 & _).
  destruct (FlushPendF6a.call_fpA ROM mem S p zp ds flush ra sp K DEFL_FR6a RNG HA HK96 TFBITS AMEMCPY HF
              (zrh_O _ _ _ _ _ _ _ HL)
              R1 m1 m X ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x27fc)) : word) HDI HAF A10 G2 A1
              ltac:(apply ret_ok_even; reflexivity) Hpre)
    as (R2 & M2 & Hms2 & HDI2 & HAF2 & R22 & R21 & Hfr2).
  destruct (frame_keepD m M2 GD regs0 (di_agreeD m1 m M2 X _ HDI HDI2) gd_frameD HFR HSPL) as (HFR2 & HSPL2).
  assert (HG2 : GCK R2).
  { unfold GCK, DflA6a_A.GCK in *. destruct HG1 as (Q2 & Q21 & Q19 & Q8 & Q20 & Q22 & Q23 & Q24).
    repeat split; [exact R22 | rewrite (Hfr2 21%bv eq_refl); exact Q21 | rewrite (Hfr2 19%bv eq_refl); exact Q19
                  | rewrite (Hfr2 8%bv eq_refl); exact Q8 | rewrite (Hfr2 20%bv eq_refl); exact Q20
                  | rewrite (Hfr2 22%bv eq_refl); exact Q22 | rewrite (Hfr2 23%bv eq_refl); exact Q23
                  | rewrite (Hfr2 24%bv eq_refl); exact Q24]. }
  destruct (DflA6a_B.gd_fpretA ROM mem S p zp ds flush ra sp RNG K HA HF R2 regs0 m1 M2 (flush_pending X) HDI2 HAF2 HFR2 HSPL2 HG2 Hao)
    as (R3 & M3 & Hms3 & HDI3 & HAF3 & HFR3 & HSPL3 & HG3 & Q0 & Q1 & Hfr3).
  pose proof (heap_stepA m1 m M2 X _ HHP HDI HDI2) as HHP2.
  pose proof (heap_stepA m1 M2 M3 _ _ HHP2 HDI2 HDI3) as HHP3.
  exists R3, M3. unfold fp_res. cbv zeta.
  assert (Hms : mstepsF s6a_segs RNG (mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x27f4)) : word) m s6a_rom)
                  (mkst R3 (DflA6a_B.gd_fpret_pc (flush_pending X)) M3 s6a_rom))
    by (eapply mstepsF_trans; [exact Hms1 | eapply mstepsF_trans; [exact Hms2 | exact Hms3]]).
  assert (K3 : getr R3 3 = getr R 3)
    by (rewrite (Hfr3 3%bv eq_refl), (Hfr2 3%bv eq_refl), (Hfr1 3%bv eq_refl); reflexivity).
  assert (K4 : getr R3 4 = getr R 4)
    by (rewrite (Hfr3 4%bv eq_refl), (Hfr2 4%bv eq_refl), (Hfr1 4%bv eq_refl); reflexivity).
  unfold DflA6a_B.gd_fpret_pc in Hms.
  destruct (cs_avail_out (ds_strm (flush_pending X)) =? 0) eqn:E; cbn [fst snd].
  - split; [exact Hms|]. do 5 (split; [assumption|]). split; [exact K3|]. split; [exact K4|].
    destruct (Q0 eq_refl) as (Q10 & Q2'). split; [exact Q2' | exact Q10].
  - split; [unfold dstg_pc; exact Hms|]. do 5 (split; [assumption|]). split; [exact K3|]. split; [exact K4|].
    destruct (Q1 eq_refl) as (Q11 & Q13). destruct HG3 as (Q2 & Q21 & Q19 & Q8 & _).
    unfold dregA, dreg_of. intros r v Hin. cbn [app In] in Hin.
    destruct Hin as [Hin|[Hin|[Hin|[Hin|[Hin|[Hin|[]]]]]]]; injection Hin as <- <-; assumption.
Qed.

(** * block_done's tail from +0x2648 *)
(* the model's block_done stage (Deflate.deflate_blocks' block_done branch before flush_pending) *)
Definition bd_stgA (X : deflate_state) : deflate_state :=
  if flush =? 1 then tr_align X
  else if negb (flush =? 5) then
    let s := tr_stored_block X None 0 0 in
    if flush =? 3 then
      let s := clear_hash s in
      if ds_lookahead s =? 0 then set_insert (set_block_start (set_strstart s 0) 0) 0 else s
    else s
  else X.

(* clear_hash as the code does it: head[hash_size - 1] := 0, then the fill of [0, hash_size - 1), then (zlib 1.4)
   slid := 0 *)
Lemma clear_hash_eqA : forall X h, ds_hash_size X = h ->
  clear_hash X = set_slid (set_head (set_head X (arr_set (ds_head X) (h - 1) 0))
                                    (arr_fill (ds_head (set_head X (arr_set (ds_head X) (h - 1) 0))) 0 (h - 1) 0)) 0.
Proof using . intros X h <-. unfold clear_hash, NIL. destruct X; reflexivity. Qed.

Lemma keeps_laA : keeps ds_lookahead true true.
Proof using .
  constructor; intros; try match goal with tt : tree_id |- _ => destruct tt end;
    match goal with ss : deflate_state |- _ => destruct ss; reflexivity end.
Qed.

Hypothesis TALIGN : TrAlignApi6a.tr_align_run6aF.
Hypothesis AMSET : asan_memset_run6aFk.

Local Ltac gck_via HG Hfr :=
  unfold GCK, DflA6a_A.GCK in *;
  let Q2 := fresh "Q2" in let Q21 := fresh "Q21" in let Q19 := fresh "Q19" in let Q8 := fresh "Q8" in
  let Q20 := fresh "Q20" in let Q22 := fresh "Q22" in let Q23 := fresh "Q23" in let Q24 := fresh "Q24" in
  destruct HG as (Q2 & Q21 & Q19 & Q8 & Q20 & Q22 & Q23 & Q24);
  repeat split; [rewrite (Hfr 2%bv eq_refl); exact Q2 | rewrite (Hfr 21%bv eq_refl); exact Q21
                | rewrite (Hfr 19%bv eq_refl); exact Q19 | rewrite (Hfr 8%bv eq_refl); exact Q8
                | rewrite (Hfr 20%bv eq_refl); exact Q20 | rewrite (Hfr 22%bv eq_refl); exact Q22
                | rewrite (Hfr 23%bv eq_refl); exact Q23 | rewrite (Hfr 24%bv eq_refl); exact Q24].

Lemma bd_tailA : forall (regs0 : bvmap 5 word) m1 R m X,
  DI m1 m X -> AF m -> FRMSD sp m regs0 -> SPLD S p flush sp m -> HEAP m -> GCK R ->
  getr R 11 = zw flush -> getr R 12 = zw strm -> rwin m HD (2 * hs) ->
  (flush = 1 -> BINV PBL X /\ ds_pending (tr_align X) <= PBL) ->
  (flush <> 1 -> flush <> 5 -> BINV PBL X /\ ds_pending (tr_stored_block X None 0 0) <= PBL) ->
  (flush = 3 -> 0 <= ds_lookahead X < 2 ^ 31) ->
  FlushPendF6a.fp_preA ds (bd_stgA X) -> 0 <= cs_avail_out (ds_strm (flush_pending (bd_stgA X))) < 2 ^ 31 ->
  PEND regs0 m1 R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x2648)) : word) m (fp_res (bd_stgA X)).
Proof using AMEMCPY AMSET HATOP HF HFRAME HK96 HL HLIVE HWF TALIGN TFBITS.
  intros regs0 m1 R m X HDI HAF HFR HSPL HHP HG P11 P13 HRW Hta Htsb Hla Hfp Hao.
  pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFRK. pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF.
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI. unfold HIGHMEM_LO in HHI.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _).
  destruct (DflA6a_B.gd_selA ROM mem S p zp ds flush ra sp RNG K HA R m HG P11 P13)
    as (R1 & Hms1 & HG1 & S5 & S10 & S1 & Sx & Hfr1).
  unfold DflA6a_B.gd_sel_pc in Hms1. unfold bd_stgA in Hfp, Hao |- *.
  pose proof HG1 as (G2 & _).
  destruct (Z.eq_dec flush 5) as [F5|F5].
  - (* Z_BLOCK *)
    assert (E1 : (flush =? 1) = false) by (apply Z.eqb_neq; lia).
    assert (E5 : (flush =? 5) = true) by (apply Z.eqb_eq; exact F5).
    rewrite E1, E5 in Hfp, Hao |- *. rewrite E5 in Hms1. cbn [negb] in Hfp, Hao |- *.
    eapply pend_trans; [exact Hms1 | exact (Hfr1 3%bv eq_refl) | exact (Hfr1 4%bv eq_refl)|].
    exact (bd_fpA regs0 m1 R1 m X HDI HAF HFR HSPL HHP HG1 (S5 F5) Hfp Hao).
  - assert (E5 : (flush =? 5) = false) by (apply Z.eqb_neq; exact F5). rewrite E5 in Hfp, Hao, Hms1 |- *.
    destruct (Z.eq_dec flush 1) as [F1|F1].
    + (* Z_PARTIAL_FLUSH: _tr_align *)
      assert (E1 : (flush =? 1) = true) by (apply Z.eqb_eq; exact F1).
      rewrite E1 in Hfp, Hao, Hms1 |- *.
      destruct (Hta F1) as (HBI & Hroom).
      destruct (DflA6a_D.call_taA ROM mem S p zp ds flush ra sp RNG K HA HF TALIGN R1 m1 m X
                  ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x2660)) : word) SP HDI HAF ltac:(apply ret_ok_even; reflexivity)
                  HBI Hroom ltac:(unfold FB_FRAME6a, DEFL_FR6a in *; lia) (S10 F5) (S1 F1) G2)
        as (R2 & m2 & Hms2 & HDI2 & HAF2 & Hfr2 & _).
      destruct (frame_keepD m m2 GD regs0 (di_agreeD m1 m m2 X _ HDI HDI2) gd_frameD HFR HSPL) as (HFR2 & HSPL2).
      pose proof (heap_stepA m1 m m2 X _ HHP HDI HDI2) as HHP2.
      assert (HG2 : GCK R2) by (gck_via HG1 Hfr2).
      destruct (DflA6a_B.gd_taretA ROM mem S p zp ds flush ra sp RNG K HA HF R2 m1 m2 (tr_align X) HDI2 HAF2 HSPL2 HG2)
        as (R3 & Hms3 & HG3 & P13' & Hfr3).
      eapply pend_trans;
        [eapply mstepsF_trans; [exact Hms1 | eapply mstepsF_trans; [exact Hms2 | exact Hms3]]
        | rewrite (Hfr3 3%bv eq_refl), (Hfr2 3%bv eq_refl), (Hfr1 3%bv eq_refl); reflexivity
        | rewrite (Hfr3 4%bv eq_refl), (Hfr2 4%bv eq_refl), (Hfr1 4%bv eq_refl); reflexivity |].
      exact (bd_fpA regs0 m1 R3 m2 (tr_align X) HDI2 HAF2 HFR2 HSPL2 HHP2 HG3 P13' Hfp Hao).
    + (* _tr_stored_block(s, 0, 0, 0) *)
      assert (E1 : (flush =? 1) = false) by (apply Z.eqb_neq; exact F1).
      rewrite E1 in Hfp, Hao, Hms1 |- *. cbn [negb] in Hfp, Hao |- *.
      destruct (Htsb F1 F5) as (HBI & Hroom). destruct (Sx F5 F1) as (X1 & X11 & X12 & X13).
      destruct (DeflCallTsbF6a.call_tsb_gA ROM mem S p zp ds flush ra sp K DEFL_FR6a RNG HA HF AMEMCPY R1 m1 m X
                  ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x26c4)) : word) SP None 0 0 0 HDI HAF
                  ltac:(apply ret_ok_even; reflexivity) HBI Hroom ltac:(lia) ltac:(lia) (conj eq_refl eq_refl)
                  ltac:(unfold TrStoredApi6a.SB_FRAME6a, AM_STK, DEFL_FR6a in *; lia) (S10 F5) X11 X12 X13 G2 X1)
        as (R2 & m2 & Hms2 & HDI2 & HAF2 & Hfr2 & _).
      destruct (frame_keepD m m2 GD regs0 (di_agreeD m1 m m2 X _ HDI HDI2) gd_frameD HFR HSPL) as (HFR2 & HSPL2).
      pose proof (heap_stepA m1 m m2 X _ HHP HDI HDI2) as HHP2.
      assert (HG2 : GCK R2) by (gck_via HG1 Hfr2).
      set (X2 := tr_stored_block X None 0 0) in *.
      destruct (DflA6a_C.gd_tsbretA ROM mem S p zp ds flush ra sp RNG K HA HF R2 regs0 m1 m2 X2 HDI2 HAF2 HFR2 HSPL2 HG2)
        as (R3 & M3 & Hms3 & HDI3 & HAF3 & HFR3 & HSPL3 & HG3 & T13 & T3 & Hfr3).
      pose proof (heap_stepA m1 m2 M3 X2 _ HHP2 HDI2 HDI3) as HHP3.
      unfold DflA6a_C.gd_tsbret_pc in Hms3.
      destruct (Z.eq_dec flush 3) as [F3|F3].
      * (* Z_FULL_FLUSH: CLEAR_HASH and the reset *)
        assert (E3 : (flush =? 3) = true) by (apply Z.eqb_eq; exact F3).
        rewrite E3 in Hfp, Hao, Hms3, HDI3 |- *. cbv beta iota in HDI3.
        destruct (T3 F3) as (A10 & A11 & A12 & A1 & A18).
        set (X3 := set_head X2 (arr_set (ds_head X2) (hs - 1) 0)) in *.
        assert (G3 : forall x, m x <> None -> M3 x <> None).
        { intros x Hx. apply (di_growD m1 m2 M3 X2 X3 HDI2 HDI3). exact (di_growD m1 m m2 X X2 HDI HDI2 x Hx). }
        pose proof (DflA6a_9.rwin_growA m M3 HD (2 * hs) HRW G3) as HRW3.
        pose proof HG3 as (G32 & _).
        destruct (DflA6a_D.call_amsA ROM mem S p zp ds flush ra sp RNG K HA HF AMSET R3 m1 M3 X3
                    ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x2760)) : word) SP HDI3 HAF3 ltac:(apply ret_ok_even; reflexivity) HRW3
                    ltac:(unfold AM_STK, DEFL_FR6a in *; lia) A10 A11 A12 A1 G32)
          as (R4 & M4 & Hms4 & HDI4 & HAF4 & R42 & Hfr4 & Hag4).
        destruct (frame_keepD M3 M4 GD regs0 (di_agreeD m1 M3 M4 X3 _ HDI3 HDI4) gd_frameD HFR3 HSPL3) as (HFR4 & HSPL4).
        pose proof (heap_stepA m1 M3 M4 X3 _ HHP3 HDI3 HDI4) as HHP4.
        assert (HG4 : GCK R4) by (gck_via HG3 Hfr4).
        set (X4 := set_head X3 (arr_fill (ds_head X3) 0 (hs - 1) 0)) in *.
        assert (Hla4 : 0 <= ds_lookahead X4 < 2 ^ 31).
        { (*                    (proof only), the placed ASan twin's cure word for word (its B6 (C), the setter-chain cure (i)):
             ds_lookahead through the two set_head's by a LOCAL projection equation and a rewrite, in the place of
             `change (ds_lookahead X4) with (ds_lookahead X2)` (106 s + a 60 s Qed here: the kernel first tried X4 = X2 as
             whole states over tr_stored_block X None 0 0) *)
          assert (PLH : forall (s : deflate_state) h, ds_lookahead (set_head s h) = ds_lookahead s) by reflexivity.
          unfold X4, X3. rewrite !PLH. subst X2.
          rewrite (k_tr_stored_block ds_lookahead true true keeps_laA eq_refl X None 0 0). exact (Hla F3). }
        (* both: s2 = S + 5932 rides across __asan_memset (callee-saved) *)
        assert (B18 : getr R4 18 = zw (S + 5932)) by (rewrite (Hfr4 18%bv eq_refl); exact A18).
        destruct (DflA6a_C.gd_msretA ROM mem S p zp ds flush ra sp RNG K HA HF R4 regs0 m1 M4 X4 HDI4 HAF4 HFR4 HSPL4 HG4
                    B18 Hla4)

          as (R5 & M5 & Hms5 & HDI5 & HAF5 & HFR5 & HSPL5 & HG5 & P13'' & Hfr5).
        pose proof (heap_stepA m1 M4 M5 X4 _ HHP4 HDI4 HDI5) as HHP5.
        assert (Ehs2 : ds_hash_size X2 = hs) by (pose proof HDI2 as (_ & _ & (_ & Eh & _)); exact Eh).
        rewrite (clear_hash_eqA X2 hs Ehs2) in Hfp, Hao |- *.
        eapply pend_trans;
          [eapply mstepsF_trans; [exact Hms1 | eapply mstepsF_trans; [exact Hms2 | eapply mstepsF_trans;
             [exact Hms3 | eapply mstepsF_trans; [exact Hms4 | exact Hms5]]]]
          | rewrite (Hfr5 3%bv eq_refl), (Hfr4 3%bv eq_refl), (Hfr3 3%bv eq_refl), (Hfr2 3%bv eq_refl),
                    (Hfr1 3%bv eq_refl); reflexivity
          | rewrite (Hfr5 4%bv eq_refl), (Hfr4 4%bv eq_refl), (Hfr3 4%bv eq_refl), (Hfr2 4%bv eq_refl),
                    (Hfr1 4%bv eq_refl); reflexivity |].
        exact (bd_fpA regs0 m1 R5 M5 _ HDI5 HAF5 HFR5 HSPL5 HHP5 HG5 P13'' Hfp Hao).
      * assert (E3 : (flush =? 3) = false) by (apply Z.eqb_neq; exact F3).
        rewrite E3 in Hfp, Hao, Hms3, HDI3 |- *. cbv beta iota in HDI3.
        eapply pend_trans;
          [eapply mstepsF_trans; [exact Hms1 | eapply mstepsF_trans; [exact Hms2 | exact Hms3]]
          | rewrite (Hfr3 3%bv eq_refl), (Hfr2 3%bv eq_refl), (Hfr1 3%bv eq_refl); reflexivity
          | rewrite (Hfr3 4%bv eq_refl), (Hfr2 4%bv eq_refl), (Hfr1 4%bv eq_refl); reflexivity |].
        exact (bd_fpA regs0 m1 R3 M3 X2 HDI3 HAF3 HFR3 HSPL3 HHP3 HG3 (T13 F3) Hfp Hao).
Qed.

End Walk.
End FXG.
