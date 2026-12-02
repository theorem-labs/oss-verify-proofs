(*            (shared C5               , rules               ):                            ,                 11-15 text                     (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                        , claim             (planner               's written             ):      port of the      
   donor named above by           (          3786b230: port_r4 +           ; retarget_r5 over AddrA changed nothing),
   then               's DnmA6a_9 recipe: FRi / FRis (DKF's image and image-shadow ranges) by r2 AddrA names, the
   tactic-only shadow_num fix, keep_arith before Z.div_mod_to_equations, text-local LiaFastL ed.4 after the last
   import,     step 1; and the zify flag override #[local] (              ). Statements otherwise the donor's. *)
(* zlib 1.4 re-walk by s6            (frame 336,        's DeflStgA         , mmap-port's DnmA6a_6         ); was reloc14                                  *)
(*                    (ASan deflate() G3b, footprint form): COMMENT (D_COM), part 3, over the gzip record: the loop's byte copy (+0x1d94, a2 = beg): gzindex++ (&s->gzindex and its shadow from the frame), put_byte(comment[gzindex]) with the comment byte's one-byte shadow check (a partial last granule takes the slow path `andi; blt`); a NUL ends the loop at +0x1e84, else back to the head +0x1b7c (cm_cpA). On DnmA6a_6's frame cells CFC and loop registers CREG. Kit: DflA6a_1's (                 ). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib BuildTreeLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflBlkApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflKit6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TrSmallApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflKitF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflStgA.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).   (*                 class A, local *)
Unset Lia Cache. Unset Nia Cache.
Local Ltac symex_read_hook ::= sh_rd.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DKitDA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DeflApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DeflPremA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DnmA6a_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DnmA6a_6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DflA6a_H.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import GzHeader DeflateGz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DflA6a_1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require LiaFastL.   (*      step 3: LAST import, text-local *)
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.   (*      step 3 *)
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     step 1 *)
Import DflA6a_1.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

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
Local Abbreviation SP := (sp - 336).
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
Proof. exact (proj1 (proj2 (dkf_open _ _ _ _ _ _ _ HF))). Qed.
Lemma FRi : rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo).
Proof. exact (proj1 (dkf_open _ _ _ _ _ _ _ HF)). Qed.
Lemma FRis : rng RNG (shadow_of AddrA.img_lo) (shadow_of AddrA.img_hi - shadow_of AddrA.img_lo).
Proof. exact (dkf_imgsh _ _ _ _ _ _ _ HF). Qed.
Lemma FRs : rng RNG S 5968.
Proof. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & H & _). exact H. Qed.
Lemma FRp : rng RNG PB PBL.
Proof. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & H & _). exact H. Qed.
Lemma FRz : rng RNG strm 112.
Proof. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & H & _). exact H. Qed.
Lemma FRsd : rng RNG (S / 2 ^ 3 + 2147450880) ((S + 5968 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1).
Proof.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & HS & _). unfold ds6_SIZE in HS.
  exact (wsr_divK RNG S 5968 ltac:(lia) ltac:(lia) H).
Qed.
Lemma FRpd : rng RNG (PB / 2 ^ 3 + 2147450880) ((PB + PBL - 1) / 2 ^ 3 - PB / 2 ^ 3 + 1).
Proof.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & _ & _ & HP & _).
  pose proof (wf_lbs _ HWF) as Wlbs.
  exact (wsr_divK RNG PB PBL ltac:(lia) ltac:(lia) H).
Qed.
Lemma FRzd : rng RNG (strm / 2 ^ 3 + 2147450880) ((strm + 112 - 1) / 2 ^ 3 - strm / 2 ^ 3 + 1).
Proof.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & _ & _ & _ & Hz & _). unfold zsl_SIZE in Hz.
  exact (wsr_divK RNG strm 112 ltac:(lia) ltac:(lia) H).
Qed.

(* speed (tactic only): lia uses only arithmetic hypotheses, but zify scans all of them and Z.div_mod_to_equations
   generalizes the divisions inside all of them; keep_arith keeps exactly the ones lia can use (BtA_1 profile) *)
Local Ltac is_arith T :=
  lazymatch T with
  | ?A /\ ?B => is_arith A; is_arith B
  | ?A \/ ?B => is_arith A; is_arith B
  | ?A <-> ?B => is_arith A; is_arith B
  | ~ ?A => is_arith A
  | @eq Z _ _ => idtac | @eq nat _ _ => idtac | @eq N _ _ => idtac | @eq positive _ _ => idtac | @eq bool _ _ => idtac
  | Z.le _ _ => idtac | Z.lt _ _ => idtac | Z.ge _ _ => idtac | Z.gt _ _ => idtac
  | le _ _ => idtac | lt _ _ => idtac | ge _ _ => idtac | gt _ _ => idtac
  | True => idtac | False => idtac
  end.
Local Ltac keep_arith :=
  repeat match goal with H : ?T |- _ =>
    lazymatch type of T with Prop => tryif is_arith T then fail else clear H end
  end.
Local Ltac lia_c := keep_arith; lia.
(* ShadowSym.sh_sep word for word, with keep_arith before each lia *)
Local Ltac sh_sep_c :=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + 2147450881 <= ?b \/ ?c <= ?x / 2 ^ 3 + 2147450880 =>
      first [ match goal with
              | Ha : amem_rng ?a ?n |- _ => apply (sh_apart_sub a n a n x b c Ha Ha); keep_arith; lia
              end
            | match goal with
              | Ha : amem_rng ?a ?n, Hb : amem_rng ?b' ?m' |- _ => apply (sh_apart_sub a n b' m' x b c Ha Hb); keep_arith; lia
              end ]
  | |- ?c <= ?x / 2 ^ 3 + 2147450880 \/ ?x / 2 ^ 3 + 2147450881 <= ?b =>
      first [ match goal with
              | Ha : amem_rng ?a ?n |- _ => apply (sh_apart_sub' a n a n x b c Ha Ha); keep_arith; lia
              end
            | match goal with
              | Ha : amem_rng ?a ?n, Hb : amem_rng ?b' ?m' |- _ => apply (sh_apart_sub' a n b' m' x b c Ha Hb); keep_arith; lia
              end ]
  end.
Local Ltac div_lia0 :=
  repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
  keep_arith; Z.div_mod_to_equations; lia.
(* r2: FRis's bounds are shadow_of terms over AddrA numerals; computed before lia (11-15 had literals) *)
Local Ltac shadow_num :=
  repeat match goal with |- context [shadow_of ?x] =>
    let v := eval vm_compute in (shadow_of x) in change (shadow_of x) with v end.
Local Ltac acc_by H := eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | shadow_num; lia].
Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- acc_in _ (zw (?X / 2 ^ 3 + _), _) =>
      lazymatch X with
      | context [p_strm p] => eapply (rng_acc_litZ _ _ _ _ _ _ FRzd); [reflexivity | lia | div_lia0]
      | context [p_pending_buf p] => eapply (rng_acc_litZ _ _ _ _ _ _ FRpd); [reflexivity | lia | div_lia0]
      | context [S] => eapply (rng_acc_litZ _ _ _ _ _ _ FRsd); [reflexivity | lia | div_lia0]
      | _ => eapply (rng_acc_litZ _ _ _ _ _ _ FRis); [reflexivity | lia | shadow_num; div_lia0]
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
Proof.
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
            | change (2 ^ 3) with 8 in *; keep_arith; Z.div_mod_to_equations; lia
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
  ((0 <=? c1) && (c1 + Z.of_nat (length bs) <=? 336) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 336)
    && ((c1 + Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? c1)))%bool = true ->
  0 <= B -> B + 336 <= 2 ^ 64 ->
  cell s6a_segs (wbytes M (zw (B + c1)) bs) (B + c2) w2 v.
Proof.
  intros M B c1 c2 w2 bs v Hc Hb HB0 HB1.
  apply andb_prop in Hb as [Hb H5]. apply andb_prop in Hb as [Hb H4]. apply andb_prop in Hb as [Hb H3].
  apply andb_prop in Hb as [H1 H2]. apply Z.leb_le in H1, H2, H3, H4.
  apply cell_write_other; [exact Hc | lia | lia | lia | lia |].
  apply Bool.orb_true_iff in H5. destruct H5 as [H5|H5]; apply Z.leb_le in H5; lia.
Qed.

Lemma cell_wo_off0D : forall M (B c2 : Z) (w2 : nat) bs v,
  cell s6a_segs M (B + c2) w2 v ->
  ((Z.of_nat (length bs) <=? 336) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 336)
    && ((Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? 0)))%bool = true ->
  0 <= B -> B + 336 <= 2 ^ 64 ->
  cell s6a_segs (wbytes M (zw B) bs) (B + c2) w2 v.
Proof.
  intros M B c2 w2 bs v Hc Hb HB0 HB1. replace (zw B) with (zw (B + 0)) by (f_equal; lia).
  apply cell_wo_offD; [exact Hc | | exact HB0 | exact HB1]. rewrite Z.add_0_l. exact Hb.
Qed.

Local Ltac frame_cells :=
  repeat (first [ apply cell_write_same_at; [reflexivity | lia | cbn; lia]
                | apply cell_write_same_eqD; [reflexivity | val_eq | lia | cbn; lia]
                | apply cell_write_same_at; [lia | lia | cbn; lia]
                | apply cell_write_same_eqD; [lia | val_eq | lia | cbn; lia]
                | lazymatch goal with HB0 : 0 <= sp - 336, HB1 : sp - 336 + 336 <= 2 ^ 64 |- _ =>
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
Proof.
  induction bs as [|b bs IH]; intros m m' a x H; cbn [wbytes]; [exact H|].
  apply IH. cbv beta. destruct (bv_eqb x a); [reflexivity | exact H].
Qed.

(* DeflKit6a's DI_st_top for any base memory m1: a store into the walk's own frame, made on both memories *)
Lemma DI_st_top2D : forall m1 m X (a : Z) bs,
  DI m1 m X -> sp - FR <= a -> a + Z.of_nat (length bs) <= sp -> DI (wbytes m1 (zw a) bs) (wbytes m (zw a) bs) X.
Proof.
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
Local Abbreviation BRm := (BR s6a_segs AddrA.d_static_l_desc AddrA.d_static_d_desc AddrA.d_static_bl_desc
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
Proof. scalar_headD (dsl_upd_status s6a_segs AddrA.d_static_l_desc AddrA.d_static_d_desc AddrA.d_static_bl_desc). Qed.
Lemma BR_st_wrapD : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 48)) (Z_to_le_bytes 4 v)) (set_wrap s v).
Proof. scalar_headD (dsl_upd_wrap s6a_segs AddrA.d_static_l_desc AddrA.d_static_d_desc AddrA.d_static_bl_desc). Qed.
Lemma BR_st_last_flushD : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 76)) (Z_to_le_bytes 4 v)) (set_last_flush s v).
Proof. scalar_headD (dsl_upd_last_flush s6a_segs AddrA.d_static_l_desc AddrA.d_static_d_desc AddrA.d_static_bl_desc). Qed.

Local Ltac di_scalarD BRL :=
  intros m1 m X v a HDI Ea; subst a; destruct HDI as (HB & HR & HS3); split;
  [ apply BRL; exact HB
  | split; [ dsred; eapply (RZ_st_S _ _ _ _ _ _ _ _ _ _ _ HH); [exact HR | exact HB | lia | rewrite length_Z_to_le_bytes; lia]
           | dsred; exact HS3 ] ].

Lemma DI_st_statusD : forall m1 m X v a, DI m1 m X -> a = S + 8 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 4 v)) (set_status X v).
Proof. di_scalarD BR_st_statusD. Qed.
Lemma DI_st_wrapD : forall m1 m X v a, DI m1 m X -> a = S + 48 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 4 v)) (set_wrap X v).
Proof. di_scalarD BR_st_wrapD. Qed.
Lemma DI_st_last_flushD : forall m1 m X v a, DI m1 m X -> a = S + 76 ->
  DI m1 (wbytes m (zw a) (Z_to_le_bytes 4 v)) (set_last_flush X v).
Proof. di_scalarD BR_st_last_flushD. Qed.

Lemma zsl_upd_msgD : forall mem' strm' p' S' st v,
  zsl_scalars s6a_segs mem' strm' p' S' st -> 0 <= strm' -> strm' + zsl_SIZE <= 2 ^ 64 ->
  zsl_scalars s6a_segs (wbytes mem' (zw (strm' + 48)) (Z_to_le_bytes 8 (zp_msg p' v))) strm' p' S' (cset_msg st v).
Proof.
  intros mem' strm' p' S' st v H HS0 HS1.
  exact (fields_write_field s6a_segs mem' strm' _ _ zsl_SIZE 6 48 8%nat (zp_msg p' v) H eq_refl
           ltac:(vm_compute; reflexivity) zsl_layout_within HS0 HS1).
Qed.

Lemma cset_msg_ioD : forall st v,
  cs_input (cset_msg st v) = cs_input st /\ cs_out_rev (cset_msg st v) = cs_out_rev st /\ cs_avail_out (cset_msg st v) = cs_avail_out st.
Proof. intros st v. destruct st; repeat split; reflexivity. Qed.

Lemma DI_st_msgD : forall m1 m X v a, DI m1 m X -> a = strm + 48 ->
  DI m1 (wbytes m (zw a) (Z_to_le_bytes 8 (zp_msg zp v))) (set_strm X (cset_msg (ds_strm X) v)).
Proof.
  intros m1 m X v a HDI ->. pose proof HDI as (HB & HR & HS3). pose proof HR as (_ & _ & _ & Zs & _ & _ & _ & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (cset_msg_ioD (ds_strm X) v) as (E1 & E2 & E3).
  apply (DI_st_strm _ _ _ _ _ _ _ _ _ _ _ HH); [exact HDI | | exact E1 | exact E2 | rewrite E2, E3; exact Eout | rewrite E3; exact Hao | lia | cbn; lia].
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS0 & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  apply (zsl_upd_msgD m strm zp S (ds_strm X) v Zs); [lia | unfold zsl_SIZE; lia].
Qed.

Lemma cset_adler_ioD : forall st v,
  cs_input (cset_adler st v) = cs_input st /\ cs_out_rev (cset_adler st v) = cs_out_rev st /\ cs_avail_out (cset_adler st v) = cs_avail_out st.
Proof. intros st v. destruct st; repeat split; reflexivity. Qed.

Lemma DI_st_adlerD : forall m1 m X v a, DI m1 m X -> a = strm + 96 -> 0 <= v < 2 ^ 64 ->
  DI m1 (wbytes m (zw a) (Z_to_le_bytes 8 v)) (set_strm X (cset_adler (ds_strm X) v)).
Proof.
  intros m1 m X v a HDI -> Hv. pose proof HDI as (HB & HR & HS3). pose proof HR as (_ & _ & _ & Zs & _ & _ & _ & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (cset_adler_ioD (ds_strm X) v) as (E1 & E2 & E3).
  apply (DI_st_strm _ _ _ _ _ _ _ _ _ _ _ HH); [exact HDI | | exact E1 | exact E2 | rewrite E2, E3; exact Eout | rewrite E3; exact Hao | lia | cbn; lia].
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS0 & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  apply (zsl_upd_adler s6a_segs m strm zp S (ds_strm X) v Zs); [lia | unfold zsl_SIZE; lia].
Qed.

Local Ltac the_DI := match goal with H : DeflKit6a.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact H end.
Local Ltac the_AF := match goal with H : AF6a _ _ _ _ _ _ _ _ |- _ => exact H end.



Local Ltac gd_fin :=
  lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-CM3" g; fail end.

Local Ltac side_closerN :=
  first [ solve [ sh_sep | rewrite Z.mod_small by lia; sh_sep ]
        | solve [ match goal with XR : exists bs, rdn _ _ _ 1 = Some bs /\ _ |- exists bs, rdn _ _ _ 1 = Some bs /\ _ =>
                    exact XR end ]
        | side_closer ].

Local Ltac run_cfgN C0 pins fuel dirs rds vbx pvx :=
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
  | |- _ => side_closerN
  end.

Local Abbreviation CFC := (DnmA6a_6.CFC S p sp).
Local Abbreviation CREG := (DnmA6a_6.CREG S p sp).

(* the exits: the loop head, the loop's end *)
Definition dfCC3 : cfg :=
  CFG [] [] [EVar 1%nat] [(addr! (AddrA.f_deflate + 0x1b78)); (addr! (AddrA.f_deflate + 0x1e7c))] [].

Local Ltac creg_in := unfold DnmA6a_6.creg_of; cbn [In]; repeat (first [left; reflexivity | right]).

Local Ltac open_creg HN beg :=
  pose proof (HN 2%bv SP ltac:(creg_in)) as P2; pose proof (HN 18%bv 2147450880 ltac:(creg_in)) as P18;
  pose proof (HN 13%bv strm ltac:(creg_in)) as P13;
  pose proof (HN 8%bv ((strm + 56) / 2 ^ 3 + 2147450880) ltac:(creg_in)) as P8;
  pose proof (HN 23%bv (strm + 56) ltac:(creg_in)) as P23; pose proof (HN 25%bv (S + 40) ltac:(creg_in)) as P25;
  pose proof (HN 22%bv ((S + 40) / 2 ^ 3 + 2147450880) ltac:(creg_in)) as P22;
  pose proof (HN 19%bv (S + 56) ltac:(creg_in)) as P19;
  pose proof (HN 21%bv ((S + 56) / 2 ^ 3 + 2147450880) ltac:(creg_in)) as P21;
  pose proof (HN 9%bv (strm + 96) ltac:(creg_in)) as P9;
  pose proof (HN 27%bv (S + 24) ltac:(creg_in)) as P27;
  pose proof (HN 20%bv (S + 16) ltac:(creg_in)) as P20;
  pose proof (HN 17%bv ((S + 16) / 2 ^ 3 + 2147450880) ltac:(creg_in)) as P17;
  pose proof (HN 26%bv (strm + 32) ltac:(creg_in)) as P26;
  pose proof (HN 24%bv (strm + 24) ltac:(creg_in)) as P24;
  pose proof (HN 12%bv beg ltac:(creg_in)) as P12.

(* the run pins of the loop registers, beg in value variable 36 (zlib 1.4: DnmA6a_6.creg_of) *)
Definition cm_pins3 : list (Z * expr) :=
  [(2, EVar 33%nat); (18, ELit 2147450880); (13, EVar 35%nat);
   (8, EAdd (EShr (EAdd (EVar 35%nat) (ELit 56)) 3) (ELit 2147450880)); (23, EAdd (EVar 35%nat) (ELit 56));
   (25, EAdd (EVar 32%nat) (ELit 40)); (22, EAdd (EShr (EAdd (EVar 32%nat) (ELit 40)) 3) (ELit 2147450880));
   (19, EAdd (EVar 32%nat) (ELit 56)); (21, EAdd (EShr (EAdd (EVar 32%nat) (ELit 56)) 3) (ELit 2147450880));
   (9, EAdd (EVar 35%nat) (ELit 96)); (27, EAdd (EVar 32%nat) (ELit 24)); (20, EAdd (EVar 32%nat) (ELit 16));
   (17, EAdd (EShr (EAdd (EVar 32%nat) (ELit 16)) 3) (ELit 2147450880));
   (26, EAdd (EVar 35%nat) (ELit 32)); (24, EAdd (EVar 35%nat) (ELit 24)); (12, EVar 36%nat)].

Local Ltac creg_out HR Hfr :=
  unfold DnmA6a_6.CREG, DnmA6a_6.creg_of; let r := fresh "r" in let v := fresh "v" in let Hin := fresh "Hin" in
  intros r v Hin; cbn [In] in Hin;
  repeat (destruct Hin as [Hin|Hin]; [injection Hin as <- <-; reg1 HR Hfr|]); destruct Hin.

Local Ltac fcells :=
  let HB0 := fresh "HB0" in let HB1 := fresh "HB1" in
  assert (HB0 : 0 <= sp - 336) by lia; assert (HB1 : sp - 336 + 336 <= 2 ^ 64) by lia;
  repeat split; frame_cells.

Local Ltac open_z HDI HAF :=
  let HB := fresh "HB" in let HRZ := fresh "HRZ" in let HS3 := fresh "HS3" in
  pose proof HDI as (HB & HRZ & HS3);
  let Hsc := fresh "Hsc" in let MS := fresh "MS" in let MP := fresh "MP" in
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & _ & _ & _ & _ & MS & MP & _);
  unfold mapped, ds6_SIZE, dsl_SIZE in MS, MP;
  let Zs := fresh "Zs" in let MF := fresh "MF" in
  pose proof HRZ as (_ & _ & _ & Zs & _ & _ & (_ & _ & _ & MF & _) & _); unfold mapped in MF;
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN);
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF; pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI; unfold HIGHMEM_LO in HHI;
  pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK; unfold DEFL_FR6a in HFK, HKF;
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (_ & AS1 & _ & _ & _ & AS5 & AS6 & _);
  let B47S := fresh "B47S" in let B47z := fresh "B47z" in let B47p := fresh "B47p" in
  assert (B47S : S + 5968 <= 2 ^ 47) by (clear - AS1; unfold amem_rng, SHB, HIGHMEM_LO, ds6_SIZE in AS1; lia);
  assert (B47z : strm + 112 <= 2 ^ 47) by (clear - AS6; unfold amem_rng, SHB, HIGHMEM_LO, zsl_SIZE in AS6; lia);
  assert (B47p : PB + PBL <= 2 ^ 47) by (clear - AS5; unfold amem_rng, SHB, HIGHMEM_LO in AS5; lia);
  unfold ds6_SIZE in AS1; unfold zsl_SIZE in AS6;
  let RTC := fresh "RTC" in let SSS := fresh "SSS" in let SPB := fresh "SPB" in let SST := fresh "SST" in
  pose proof HAF as (RTC & SSS & _ & _ & _ & SPB & SST & _); unfold ds6_SIZE, zsl_SIZE in SSS, SST;
  let C16 := fresh "C16" in let C40 := fresh "C40" in let C64 := fresh "C64" in let C56 := fresh "C56" in
  pose proof (ds6a_pending_buf _ _ _ _ Hsc) as C16; pose proof (ds6a_pending _ _ _ _ Hsc) as C40;
  pose proof (DKitDA.ds6a_gzindexD _ _ _ _ Hsc) as C64; pose proof (DKitDA.ds6a_gzheadD _ _ _ _ Hsc) as C56;
  unfold cell in C16, C40, C64, C56;
  let A01 := fresh "A01" in let A05 := fresh "A05" in let A06 := fresh "A06" in
  let A15 := fresh "A15" in let A16 := fresh "A16" in let A56 := fresh "A56" in
  apartF 0%nat 1%nat A01; apartF 0%nat 5%nat A05; apartF 0%nat 6%nat A06;
  apartF 1%nat 5%nat A15; apartF 1%nat 6%nat A16; apartF 5%nat 6%nat A56.

Local Ltac open_fs HDI HSPL HFR :=
  pose proof HDI as (_ & (_ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & Eo & Ho & _)) & _);
  pose proof HSPL as HSPL0;
  unfold SPLD, DEFL_FR6a in HSPL;
  pose proof HSPL as (L96 & L104 & L112 & L120 & L160 & L168 & L176 & L184 & L192 & L200 & L208 & L216 & L224);
  unfold cell in L96, L104, L112, L120, L160, L168, L176, L184, L192, L200, L208, L216, L224;
  pose proof HFR as (F1 & F8 & F9 & F18 & F19 & F20 & F21 & F22 & F23 & F24 & F25 & F26 & F27).

(* a range apart from a franges list is apart from its head (a nonempty region) and from its tail (D6U/Defl6x_1's) *)
Lemma disj_subN : forall F a n b k, disj_franges F a n -> a <= b -> b + k <= a + n -> disj_franges F b k.
Proof. intros F a n b k H H1 H2 x Hx. apply H. lia. Qed.
Lemma disj_headN : forall lo len F a n, disj_franges ((lo, len) :: F) a n -> 0 < n -> 0 < len ->
  a + n <= lo \/ lo + len <= a.
Proof.
  intros lo len F a n H Hn Hl.
  destruct (Z_le_gt_dec (a + n) lo); [left; lia|]. destruct (Z_le_gt_dec (lo + len) a); [right; lia|].
  exfalso. apply (H (Z.max a lo)); [lia | cbn [in_franges]; left; lia].
Qed.
Lemma disj_tlN : forall e F a n, disj_franges (e :: F) a n -> disj_franges F a n.
Proof. intros [lo len] F a n H x Hx Hin. apply (H x Hx). cbn [in_franges]. right. exact Hin. Qed.

Lemma pending_gziN : forall Y g, ds_pending (set_gzindex Y g) = ds_pending Y.
Proof. intros [] g. reflexivity. Qed.

(** * The gzip record (deflate()'s call premises over its entry memory, as unit-d's DGzA_7 / DGzA_8 take them) *)
Variable L : ABase.alayout.
Variables (G E N C : Z) (gzh : gz_header).
Hypothesis HGX : DeflApiF6a.gzx_cellsA mem G E N C gzh.
Hypothesis HGA : DeflApiF6a.gzx_apartA S p zp ds sp K L G E N C gzh.
Hypothesis HGS : DeflPremA.gzx_shA mem RNG G E N C gzh.
Let FRg : rng RNG G 80 := ltac:(pose proof HGS as ((_ & _ & H & _) & _); exact H).
Let FRgd : rng RNG (G / 2 ^ 3 + 2147450880) ((G + 80 - 1) / 2 ^ 3 - G / 2 ^ 3 + 1) :=
  ltac:(pose proof HGS as ((_ & _ & _ & H) & _); pose proof HGX as (G0 & _);
        exact (wsr_divK RNG G 80 ltac:(lia) ltac:(lia) H)).

(* the comment string's footprint (FRn / FRnd) is a hypothesis of the walk, found by the hook *)
Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- acc_in _ (zw (?X / 2 ^ 3 + _), _) =>
      lazymatch X with
      | context [p_strm p] => eapply (rng_acc_litZ _ _ _ _ _ _ FRzd); [reflexivity | lia | div_lia0]
      | context [p_pending_buf p] => eapply (rng_acc_litZ _ _ _ _ _ _ FRpd); [reflexivity | lia | div_lia0]
      | context [G] => eapply (rng_acc_litZ _ _ _ _ _ _ FRgd); [reflexivity | lia | div_lia0]
      | context [C] => match goal with H : rng RNG (C / 2 ^ 3 + 2147450880) _ |- _ =>
                         eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | div_lia0] end
      | context [S] => eapply (rng_acc_litZ _ _ _ _ _ _ FRsd); [reflexivity | lia | div_lia0]
      | _ => eapply (rng_acc_litZ _ _ _ _ _ _ FRis); [reflexivity | lia | shadow_num; div_lia0]
      end
  | |- acc_in _ (zw ?E, _) =>
      lazymatch E with
      | context [sp] => acc_by FRf
      | context [p_strm p] => acc_by FRz
      | context [p_pending_buf p] => acc_by FRp
      | context [G] => acc_by FRg
      | context [C] => match goal with H : rng RNG C _ |- _ => acc_by H end
      | context [S] => acc_by FRs
      | _ => first [acc_by FRi | acc_by FRis]
      end
  end.

Local Ltac open_rec HDI m1 m Y :=
  let DA := fresh "DA" in
  assert (DA : forall o (w : nat), In (o, Z.of_nat w) DeflApiF6a.gzx_rcellsA ->
                 disj_franges (ZRF K S sp p zp ds) (G + o) (Z.of_nat w))
    by (intros o w Hin; eapply DKitDA.disj_zrf_of_gzxD; pose proof HGA as (AG & _); exact (AG o (Z.of_nat w) Hin));
  let SG := fresh "SG" in let WG := fresh "WG" in
  pose proof HGS as ((SG & WG & _ & _) & _);
  let WG1 := fresh "WG1" in
  assert (WG1 : G + 80 <= 2 ^ 47) by (destruct WG as (WG' & _); unfold amem_rng, SHB, HIGHMEM_LO in WG'; lia);
  apply (DKitDA.shz_mD ROM mem S p zp ds flush ra sp K HA m1 m Y) in SG; [| exact HDI | lia | lia | exact WG1];
  apply DKitDA.shz_shz0D in SG; [| rewrite Zplus_mod; match goal with H : G mod 8 = 0 |- _ => rewrite H end; reflexivity
                                | lia | lia];
  clear WG.

(** * +0x1d8c, the byte copy (a2 = beg; zlib 1.4, s6           , a14.dis        ): gzindex++ (&s->gzindex from
    SP + 136, its shadow from SP + 128), put_byte(comment[gzindex]) (s9 = &s->pending, s4 = &s->pending_buf, a7 and
    s6 their shadows); a NUL ends the loop at +0x1e7c, else back to the head +0x1b78. The path's branch vector and
    its fifteen reads are 1.3.1's, read by read *)
Definition cm_cp_pc (l : list Z) (Y : deflate_state) : word :=
  if buf_get l (ds_gzindex Y) =? 0 then ((waddr! (AddrA.f_deflate + 0x1e7c)) : word)
  else ((waddr! (AddrA.f_deflate + 0x1b78)) : word).

Lemma cm_cpA : forall regs (regs0 : bvmap 5 word) m1 m Y beg l,
  DI m1 m Y -> AF m -> FRMSD sp m regs0 -> SPLD S p flush sp m -> SPLD176 S sp m -> CFC m -> CREG beg regs ->
  ds_gzhead Y = G -> gzh_comment gzh = Some l ->
  0 <= ds_gzindex Y <= Z.of_nat (DeflPremA.nul_lenA l) -> 0 <= ds_pending Y -> ds_pending Y + 1 <= PBL ->
  0 <= beg < 2 ^ 31 ->
  exists R M,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate + 0x1d8c)) : word) m s6a_rom)
            (mkst R (cm_cp_pc l Y) M s6a_rom)
    /\ DI m1 M (put_byte (set_gzindex Y (ds_gzindex Y + 1)) (buf_get l (ds_gzindex Y)))
    /\ AF M /\ FRMSD sp M regs0 /\ SPLD S p flush sp M /\ SPLD176 S sp M /\ CFC M /\ CREG beg R
    /\ getr R 3 = getr regs 3 /\ getr R 4 = getr regs 4.
Proof.
  intros regs regs0 m1 m Y beg l HDI HAF HFR HSPL H176 HNF HN EG EN Hgz Hp0 Hp1 Hb.
  open_creg HN beg. open_z HDI HAF. open_fs HDI HSPL HFR.
  pose proof HNF as HNF0. unfold DnmA6a_6.CFC in HNF.
  pose proof HNF as (N40 & N48 & N56 & N64 & N72 & N80 & N88 & N128 & N136 & N144).
  unfold cell in N40, N48, N56, N64, N72, N80, N88, N128, N136, N144.
  pose proof (wf_lbs _ HWF) as Wlbs.
  pose proof HGX as (Gp0 & Gp1 & Gp8 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & CN & RN & _ & _ & _ & _ & SN).
  open_rec HDI m1 m Y.
  apply (DKitDA.cell_mD ROM mem S p zp ds sp K m1 m Y) in CN;
    [| exact HDI | apply (DA 56 8%nat); cbn; tauto | lia | cbn; lia].
  rewrite EG in C56. unfold cell in CN.
  rewrite EN in SN. destruct SN as (N0 & N1 & Cs & Bs).
  (* the comment string: its footprint, its shadow at m, its apartness from the state and the pending buffer *)
  assert (SNs : DeflPremA.aslice_okA mem RNG C (Z.of_nat (DeflPremA.nul_lenA l) + 1))
    by (pose proof HGS as (_ & _ & _ & HGc); lazymatch type of HGc with _ /\ _ => destruct HGc as (HGc & _) | _ => idtac end; exact (HGc l EN)).
  destruct SNs as (SNz & SNw & FRn & FRnw).
  pose proof SNw as (SNa & _). pose proof SNa as SNa'. unfold amem_rng, SHB, HIGHMEM_LO in SNa'.
  pose proof (wsr_divK RNG C (Z.of_nat (DeflPremA.nul_lenA l) + 1) ltac:(lia) ltac:(lia) FRnw) as FRnd.
  apply (DKitDA.shz_mD ROM mem S p zp ds flush ra sp K HA m1 m Y) in SNz; [| exact HDI | lia | lia | lia].
  assert (AN0 : disj_franges (DeflApiF6a.gzx_regionsA S p zp ds sp K L) C (Z.of_nat (DeflPremA.nul_lenA l) + 1))
    by (pose proof HGA as (_ & _ & _ & HGc); lazymatch type of HGc with _ /\ _ => destruct HGc as (HGc & _) | _ => idtac end; exact (HGc l EN)).
  pose proof AN0 as AN. unfold DeflApiF6a.gzx_regionsA in AN. cbn [app] in AN.
  pose proof (disj_headN _ _ _ _ _ (disj_tlN _ _ _ _ AN) ltac:(lia) ltac:(unfold ds6a_SIZE; lia)) as ANS.
  pose proof (disj_headN _ _ _ _ _ (disj_tlN _ _ _ _ (disj_tlN _ _ _ _ (disj_tlN _ _ _ _ (disj_tlN _ _ _ _
                (disj_tlN _ _ _ _ AN))))) ltac:(lia) ltac:(lia)) as ANP.
  unfold ds6a_SIZE in ANS. clear AN.
  (* the byte at gzindex, at m *)
  pose proof (Cs (ds_gzindex Y) ltac:(lia)) as Ci. rewrite Z.mul_1_l in Ci.
  pose proof (Bs (ds_gzindex Y) ltac:(lia)) as Bi.
  assert (DN : disj_franges (ZRF K S sp p zp ds) (C + ds_gzindex Y) (Z.of_nat 1)).
  { eapply DKitDA.disj_zrf_of_gzxD. eapply disj_subN; [exact AN0 | lia | cbn; lia]. }
  apply (DKitDA.cell_mD ROM mem S p zp ds sp K m1 m Y) in Ci; [| exact HDI | exact DN | lia | cbn; lia].
  unfold cell in Ci. clear Cs DN.
  (* its shadow byte *)
  destruct (sh_byte s6a_segs m C (Z.of_nat (DeflPremA.nul_lenA l) + 1) (C + ds_gzindex Y) SNz
              ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (k & Hk8 & Hok & XR).
  Local Ltac cp_fin HDI HAF Y l :=
    pose proof (DnmA6a_1.DI_st_gzindexN ROM mem S p zp ds flush ra sp K HA _ _ Y (ds_gzindex Y + 1) (S + 64) HDI eq_refl)
      as D1;
    pose proof (DflA6a_H.DI_pbyteT ROM mem S p zp ds flush ra sp K HA _ _ (set_gzindex Y (ds_gzindex Y + 1))
                  (p_pending_buf p + ds_pending Y) (buf_get l (ds_gzindex Y)) (ds_pending Y + 1) D1
                  ltac:(rewrite pending_gziN; reflexivity) ltac:(rewrite pending_gziN; reflexivity)
                  ltac:(rewrite pending_gziN; lia)) as D2;
    pose proof (AF_wbytes _ _ _ _ _ _ _ _ _ _ _ HA (ds_strm Y) _ (S + 64) (Z_to_le_bytes 8 (ds_gzindex Y + 1)) HAF
                  ltac:(lia) ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)
                  ltac:(rewrite ?length_Z_to_le_bytes; unfold DeflKit6a.GDo; apply sub_franges_later;
                        apply sub_franges_here; unfold ds6_SIZE; cbn; lia) ltac:(lia)) as G1;
    pose proof (DflA6a_H.AF_pbyteT ROM mem S p zp ds flush ra sp K HA _ (ds_strm Y) (p_pending_buf p + ds_pending Y)
                  (ds_pending Y + 1) (buf_get l (ds_gzindex Y)) G1 ltac:(lia) ltac:(lia) ltac:(lia)) as G2;
    lazymatch goal with Hms : mstepsF _ _ _ (mkst ?R _ ?M _), HR : regs_ok _ _ _, Hfr : forall r : reg, _,
                        HFRx : FRMSD sp ?m0 ?rg0, HSPLx : SPLD S p flush sp ?m0, H176x : SPLD176 S sp ?m0,
                        HNFx : DnmA6a_6.CFC S p sp ?m0 |- _ =>
      let T := fresh "T" in
      assert (T : forall a (w : nat) v, SP <= a -> a + Z.of_nat w <= sp -> cell s6a_segs m0 a w v ->
                    cell s6a_segs M a w v)
        by (intros a w v Ha Hw Hc; unfold DEFL_FR6a in *;
            repeat (apply cell_write_other;
                    [ | lia | cbn; lia | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                    | rewrite ?length_Z_to_le_bytes; cbn; lia ]);
            exact Hc);
      let FR' := fresh "FR'" in let SP' := fresh "SP'" in let S176' := fresh "S176'" in
      let NF' := fresh "NF'" in
      destruct (DnmA6a_6.frame_keepC S p flush sp m0 M rg0 T HFRx HSPLx H176x HNFx) as (FR' & SP' & S176' & NF');
      exists R, M;
      split; [exact Hms|]; split; [exact D2|]; split; [exact G2|];
      split; [exact FR'|]; split; [exact SP'|]; split; [exact S176'|]; split; [exact NF'|];
      split; [creg_out HR Hfr|];
      split; [exact (Hfr 3%bv eq_refl) | exact (Hfr 4%bv eq_refl)]
    end.
  Local Ltac xr_rd :=
    try (match goal with XR : exists bs, rdn _ _ _ 1 = Some bs /\ _ |- exists bs, rdn _ _ _ 1 = Some bs /\ _ =>
           exact XR end).
  clear A01 A05 A06 A15 A16 A56 ANP.
  unfold cm_cp_pc.
  destruct (Z.eq_dec k 0) as [K0|K0].
  - subst k. clear Hok.
    destruct (Z.eqb_spec (buf_get l (ds_gzindex Y)) 0) as [Z0|Z0].
    + run_cfgN dfCC3 cm_pins3 80%nat [true; true; true; false; true; true; false; false]
        [RVal (ELit 0); RVal (EVar 37%nat); RVal (ELit 0);
         RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 64)) 3) (ELit 2147450880)); RVal (ELit 0);
         RVal (EAdd (EVar 32%nat) (ELit 64)); RVal (EVar 38%nat); RVal (EVar 39%nat);
         RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (EVar 40%nat); RVal (EVar 41%nat); RVal (EVar 42%nat);
         RVal (ELit 0)]
        [(36%nat, 2 ^ 31); (37%nat, 2 ^ 64 - 80); (38%nat, 2 ^ 47); (39%nat, 2 ^ 47); (40%nat, 2 ^ 31);
         (41%nat, 2 ^ 63); (42%nat, 2 ^ 8)]
        [beg; G; ds_gzindex Y; C; ds_pending Y; PB; buf_get l (ds_gzindex Y)].
      all: xr_rd.
      all: try solve [spill_rd].
      all: try solve [sh_sep | rewrite Z.mod_small by lia; sh_sep].
      all: gd_fin.
      clear ANS. apartF 0%nat 1%nat A01. apartF 0%nat 5%nat A05. cp_fin HDI HAF Y l.
    + run_cfgN dfCC3 cm_pins3 80%nat [true; true; true; false; true; true; false; true]
        [RVal (ELit 0); RVal (EVar 37%nat); RVal (ELit 0);
         RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 64)) 3) (ELit 2147450880)); RVal (ELit 0);
         RVal (EAdd (EVar 32%nat) (ELit 64)); RVal (EVar 38%nat); RVal (EVar 39%nat);
         RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (EVar 40%nat); RVal (EVar 41%nat); RVal (EVar 42%nat);
         RVal (ELit 0)]
        [(36%nat, 2 ^ 31); (37%nat, 2 ^ 64 - 80); (38%nat, 2 ^ 47); (39%nat, 2 ^ 47); (40%nat, 2 ^ 31);
         (41%nat, 2 ^ 63); (42%nat, 2 ^ 8)]
        [beg; G; ds_gzindex Y; C; ds_pending Y; PB; buf_get l (ds_gzindex Y)].
      all: xr_rd.
      all: try solve [spill_rd].
      all: try solve [sh_sep | rewrite Z.mod_small by lia; sh_sep].
      all: gd_fin.
      clear ANS. apartF 0%nat 1%nat A01. apartF 0%nat 5%nat A05. cp_fin HDI HAF Y l.
  - pose proof (addr_slow1 (C + ds_gzindex Y) k ltac:(lia) Hok K0) as (Ks1 & Ks2). clear Hok.
    destruct (Z.eqb_spec (buf_get l (ds_gzindex Y)) 0) as [Z0|Z0].
    + run_cfgN dfCC3 cm_pins3 80%nat [true; true; true; true; true; true; true; false; false]
        [RVal (ELit 0); RVal (EVar 37%nat); RVal (ELit 0);
         RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 64)) 3) (ELit 2147450880)); RVal (ELit 0);
         RVal (EAdd (EVar 32%nat) (ELit 64)); RVal (EVar 38%nat); RVal (EVar 39%nat);
         RVal (EVar 43%nat); RVal (ELit 0); RVal (ELit 0); RVal (EVar 40%nat); RVal (EVar 41%nat); RVal (EVar 42%nat);
         RVal (ELit 0)]
        [(36%nat, 2 ^ 31); (37%nat, 2 ^ 64 - 80); (38%nat, 2 ^ 47); (39%nat, 2 ^ 47); (40%nat, 2 ^ 31);
         (41%nat, 2 ^ 63); (42%nat, 2 ^ 8); (43%nat, 8)]
        [beg; G; ds_gzindex Y; C; ds_pending Y; PB; buf_get l (ds_gzindex Y); k].
      all: xr_rd.
      all: try solve [spill_rd].
      all: try solve [sh_sep | rewrite Z.mod_small by lia; sh_sep].
      all: gd_fin.
      clear ANS. apartF 0%nat 1%nat A01. apartF 0%nat 5%nat A05. cp_fin HDI HAF Y l.
    + run_cfgN dfCC3 cm_pins3 80%nat [true; true; true; true; true; true; true; false; true]
        [RVal (ELit 0); RVal (EVar 37%nat); RVal (ELit 0);
         RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 64)) 3) (ELit 2147450880)); RVal (ELit 0);
         RVal (EAdd (EVar 32%nat) (ELit 64)); RVal (EVar 38%nat); RVal (EVar 39%nat);
         RVal (EVar 43%nat); RVal (ELit 0); RVal (ELit 0); RVal (EVar 40%nat); RVal (EVar 41%nat); RVal (EVar 42%nat);
         RVal (ELit 0)]
        [(36%nat, 2 ^ 31); (37%nat, 2 ^ 64 - 80); (38%nat, 2 ^ 47); (39%nat, 2 ^ 47); (40%nat, 2 ^ 31);
         (41%nat, 2 ^ 63); (42%nat, 2 ^ 8); (43%nat, 8)]
        [beg; G; ds_gzindex Y; C; ds_pending Y; PB; buf_get l (ds_gzindex Y); k].
      all: xr_rd.
      all: try solve [spill_rd].
      all: try solve [sh_sep | rewrite Z.mod_small by lia; sh_sep].
      all: gd_fin.
      clear ANS. apartF 0%nat 1%nat A01. apartF 0%nat 5%nat A05. cp_fin HDI HAF Y l.
Qed.

End Walk.
End FXG.
