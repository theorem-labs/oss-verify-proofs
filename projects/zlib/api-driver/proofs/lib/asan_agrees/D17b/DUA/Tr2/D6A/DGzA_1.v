(*            (shared C5               , rules               ):                          ,                 11-15 text                   (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* RETARGET (         ,           ,             ):                (         ) with the AddrA qualifier wrote no change:
   the text holds no image value. Relabel only: the statements are the 11-15 ones. *)
(* reloc14 6afaaa3200278681b084ac5e8c60e3fa *)
(* unit-d            (ASan deflate() G2, the GZIP_STATE stage at D_GZ = +0x8a0;          ): the walk's head and the
   first case, D_GZ with a status other than 57: `li a2,57; add s2,s11,56; sd s2,176(sp); bne a0,a2,+0x10ec` (the frame
   slot SP + 176 = &s->gzhead, then the EXTRA test). Against DeflStgA r1 (D_EXB) and G6's stage cases
   (D6A/DeflChainA: ST_GZ0). NEW.
                      (zlib 1.4): `li a2,57; add s3,s11,56; sd s3,152(sp); sd s5,32(sp); bne a0,a2,+0x10fc`
   (DeflStgA 1.4: SPLD176 = SP + 152 / SP + 32); after crc32 the 1.3.1 path with s3 / s2 / s9 / s6 for 1.3.1's
   s2 / s5 / s8 / s9 and strm at SP + 224; the epilogue stop +0x29d0. *)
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
  ZIface GzHeader DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate DeflateGz LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflBlkApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflKit6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TrSmallApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflKitF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflStgA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflChainA_M. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflPreA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DKitDA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require FrameA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require KeepA6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import Ck6aStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import CkNullF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require DeflateSetters.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     step 1 (         , proof only) *)
Local Ltac symex_read_hook ::= sh_rd.
(*           speed (proof only):          's DRlA6a_4b speed edition         , ported: a shadow byte's address bound, for the
   runs' side goals, and E1.SymEx2Tac.symex_auto word for word with these two shapes tried first *)
Lemma sh_top_leS : forall x, x <= 2 ^ 64 -> x / 2 ^ 3 + 2147450881 <= 2 ^ 64.
Proof. intros x Hx. assert (x / 2 ^ 3 <= 2 ^ 61) by (apply Z.div_le_upper_bound; lia). lia. Qed.
Lemma sh_bot_leS : forall x, 0 <= x -> 0 <= x / 2 ^ 3 + 2147450880.
Proof. intros x Hx. assert (0 <= x / 2 ^ 3) by (apply Z.div_pos; lia). lia. Qed.
#[local] Ltac symex_auto ::=
  try solve [ lazymatch goal with
              | |- ?x / 2 ^ 3 + 2147450881 <= 2 ^ 64 => apply (sh_top_leS x); lia
              | |- 0 <= ?x / 2 ^ 3 + 2147450880 => apply (sh_bot_leS x); lia
              end
            | assumption
            | reflexivity
            | (lazymatch goal with |- ?G => symex_arith_prop G end); lia
            | symex_ret_auto
            | symex_read_auto
            | symex_store_auto
            | symex_sok_auto
            | lia
            | split; lia ].
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(* the stage's stops: the D_EX / D_EXB entries, the epilogue, and the callees *)
Definition dgCA : cfg :=
  CFG [] [] [EVar 1%nat]
      [(addr! (AddrA.f_deflate + 0x10fc)); (addr! (AddrA.f_deflate + 0x1104)); (addr! (AddrA.f_deflate + 0x29d0));
       (addr! (AddrA.f_deflate + 0x9b4));
       AddrA.f_crc32; AddrA.f_flush_pending] [].

Definition dgVBA : bounds := [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 6); (35%nat, 2 ^ 63)].

Section Walk.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word)
          (sp : Z) (RNG : footprint) (K : Z).
Variable AHEAPa : ABase.alayout -> footprint -> AsanCtrl.astate -> list ABase.ablock -> (word -> option byte) -> Prop.
Variables (L : ABase.alayout) (st : AsanCtrl.astate) (LB : list ABase.ablock).
Local Abbreviation strm := (p_strm p).
Local Abbreviation SP := (sp - 336).
Hypothesis HA : DKHA ROM mem S p zp ds flush ra sp K DEFL_FR6a.
Hypothesis HF : DKF RNG K S sp p zp ds.
(* the heap at any memory that agrees with deflate()'s entry memory outside its regions and keeps its cells (from
   the heap at entry by FrameHeapA.aheap_frame_a: every ZRF range is a client range) *)
Hypothesis HKM : forall m', agree_out (ZRF K S sp p zp ds) mem m' -> (forall x, mem x <> None -> m' x <> None) ->
  AHEAPa L RNG st LB m'.
(* the callees: crc32(0, Z_NULL, 0) (       's, asked       ), flush_pending's (FlushPendF6a); the instance's ROM keeps
   the memory invariant *)
Hypothesis CRCNF : crc32_null_run6aF.
Hypothesis TFBITS : tr_flush_bits_run6aF.
Hypothesis AMEMCPY : asan_memcpy_run6aFk.
Hypothesis HROMI : forall m, ROM m -> Mem.mem_inv s6a_segs m.
(* the window under deflate()'s frame holds flush_pending's 96 bytes and __asan_memcpy's 4096 (and crc32's 144) *)
Hypothesis HKW : DEFL_FR6a + 96 + 4096 <= K.
Let HH : DKH ROM mem S p zp ds flush ra sp K DEFL_FR6a := dka_h _ _ _ _ _ _ _ _ _ _ _ HA.
Let HL : ZRH6a K mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Local Abbreviation DI := (DeflKit6a.DI ROM mem S p zp ds sp K DEFL_FR6a).
Local Abbreviation AF := (AF6a S p zp ds sp K DEFL_FR6a).
Local Abbreviation STMT := (dstg_stmtA ROM mem S p zp ds flush sp RNG K AHEAPa L st LB).
Local Abbreviation DREG := (dregA S p flush sp).

Let FRf : rng RNG (sp - K) K := ltac:(eapply FRfD; eassumption).
Let FRi : rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) := ltac:(eapply FRiD; eassumption).
Let FRs : rng RNG S 5968 := ltac:(eapply FRsD; eassumption).
Let FRp : rng RNG (p_pending_buf p) (ds_lit_bufsize ds * 4) := ltac:(eapply FRpD; eassumption).
Let FRz : rng RNG strm 112 := ltac:(eapply FRzD; eassumption).
Let FRsd : rng RNG (S / 2 ^ 3 + 2147450880) ((S + 5968 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1) :=
  ltac:(eapply FRsdD; eassumption).
Let FRpd : rng RNG (p_pending_buf p / 2 ^ 3 + 2147450880)
             ((p_pending_buf p + ds_lit_bufsize ds * 4 - 1) / 2 ^ 3 - p_pending_buf p / 2 ^ 3 + 1) :=
  ltac:(eapply FRpdD; eassumption).
Let FRzd : rng RNG (strm / 2 ^ 3 + 2147450880) ((strm + 112 - 1) / 2 ^ 3 - strm / 2 ^ 3 + 1) :=
  ltac:(eapply FRzdD; eassumption).
Let FRis : rng RNG (shadow_of AddrA.img_lo) (shadow_of AddrA.img_hi - shadow_of AddrA.img_lo) := ltac:(eapply FRisD; eassumption).

(*             (    , proof only): keep only the Z-arithmetic facts before a whole-context Z.div_mod_to_equations
   (w55 Ltac profile: 72 percent of InitBlk6a's run-320 sentence was that tactic generalizing every division in the
   context). The 11-15 tactics stay as the fallback of each first [..]. *)
Local Ltac is_arithZ T :=
  lazymatch T with
  | ?A /\ ?B => is_arithZ A; is_arithZ B
  | @eq Z _ _ => idtac
  | ~ (@eq Z _ _) => idtac
  | Z.le _ _ => idtac
  | Z.lt _ _ => idtac
  | Z.ge _ _ => idtac
  | Z.gt _ _ => idtac
  end.
Local Ltac keep_arith :=
  repeat match goal with
         | H : ?T |- _ =>
             lazymatch type of T with Prop => idtac end;
             tryif is_arithZ T then fail else clear H
         end.
Local Ltac div_lia0 :=
  first [ (repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
           keep_arith; Z.div_mod_to_equations; lia)
        | (repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
           Z.div_mod_to_equations; lia) ].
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

(* a spill read whose value is a shadow address: its bound goes through the division (       's DflA6a_1) *)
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

Local Ltac apartF i j H :=
  pose proof (apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6_SIZE, dsl_SIZE, zsl_SIZE in H.

(* a disjointness between two of deflate()'s regions (the frame, the state, the pending buffer, the stream): the
   regions' pairwise apartness, brought in only here (each is a disjunction, and lia splits on all of them) *)
Local Ltac apart_close :=
  lazymatch goal with |- _ \/ _ => idtac end;
  let A01 := fresh "A" in let A05 := fresh "A" in let A06 := fresh "A" in
  let A15 := fresh "A" in let A16 := fresh "A" in let A56 := fresh "A" in
  apartF 0%nat 1%nat A01; apartF 0%nat 5%nat A05; apartF 0%nat 6%nat A06;
  apartF 1%nat 5%nat A15; apartF 1%nat 6%nat A16; apartF 5%nat 6%nat A56; lia.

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
            | first [ (keep_arith; change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia)
                    | (change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia) ]
            | symexF_acc
            | spill_rd
            | apart_close ].

(*           speed (proof only,          's side_fast): the shadow-address bound goals first, by the lemmas above;
   side_closer for the rest and as the fallback *)
Local Ltac side_fast :=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + 2147450881 <= 2 ^ 64 => first [ apply (sh_top_leS x); lia | side_closer ]
  | |- 0 <= ?x / 2 ^ 3 + 2147450880 => first [ apply (sh_bot_leS x); lia | side_closer ]
  | |- _ => side_closer
  end.
Local Ltac run_gen pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dgVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  let C := eval vm_compute in dgCA in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF s6a_segs C fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_fast
  end.

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

(* a register at the run's end: kept from the entry, or the run's value *)
Local Ltac reg1 HR Hfr :=
  first [ lazymatch goal with |- getr ?R ?r = _ => rewrite (Hfr r eq_refl); assumption end
        | let A := fresh "A" in
          lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A;
            first [ assumption
                  | lazymatch goal with |- ?a = ?a => reflexivity end
                  | f_equal; lia
                  | f_equal; repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
                  | rewrite zw_u; first [assumption | reflexivity]
                  | lazymatch goal with |- zw ?a = _ => lazymatch isZcst a with true => apply bv_eq; vm_compute; reflexivity end end ] end ].

(* the registers at an entry, one In fact each *)
Local Ltac dreg_at HREG r v H := pose proof (HREG r v ltac:(cbn [dreg_of app In]; tauto)) as H.

(* the frame cells across the run's frame stores *)
Local Ltac frame_cells :=
  repeat (first [ apply cell_write_same_at; [reflexivity | lia | cbn; lia]
                | apply cell_write_same_eqD; [reflexivity | first [reflexivity | lia] | lia | cbn; lia]
                | apply cell_write_same_at; [lia | lia | cbn; lia]
                | apply cell_write_same_eqD; [lia | first [reflexivity | lia] | lia | cbn; lia]
                | lazymatch goal with HB0 : 0 <= sp - 336, HB1 : sp - 336 + 336 <= 2 ^ 64 |- _ =>
                    first [ apply cell_wo_offD; [ | vm_compute; reflexivity | exact HB0 | exact HB1]
                          | apply cell_wo_off0D; [ | vm_compute; reflexivity | exact HB0 | exact HB1] ] end ]);
  try assumption.

(** * D_GZ, status <> 57: the GZIP test falls through to the EXTRA test, with SP + 176 = S + 56 stored *)
Lemma gz0_stg : STMT D_GZ (fun X => ds_status X <> GZIP_STATE /\ P_STA X) stg_id (fun _ => D_EX) (fun _ _ => True).
Proof.
  intros regs regs0 m1 m X HDI HAFD HREG (Ns & Hst). unfold P_STA in Hst.
  cbn [stg_id fst snd].
  destruct HAFD as (HAF & HFRM & HSPL & (_ & H144) & HHP).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl.
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  pose proof HDI as (HB & HRZ & HS3). pose proof HRZ as (_ & _ & _ & _ & _ & _ & (HRC & HRD & HAG & MF & HGR) & HC).
  unfold mapped in MF.
  unfold HIGHMEM_LO, DEFL_FR6a in *.
  dreg_at HREG (2%bv : reg) (sp - 336) R2. dreg_at HREG (27%bv : reg) S R27.
  dreg_at HREG (10%bv : reg) (ds_status X) R10. dreg_at HREG (21%bv : reg) (S + 76) R21.
  run_gen ([(10, EVar 36%nat); (27, EVar 32%nat); (2, EVar 33%nat); (21, EAdd (EVar 32%nat) (ELit 76))]) 10%nat [true]
    ([] : list (option expr)) [(36%nat, 2 ^ 31)] [ds_status X].
  set (bs := Z_to_le_bytes 8 (S + 56)) in Hms.
  set (bs2 := Z_to_le_bytes 8 (S + 76)) in Hms.
  assert (Lbs : Z.of_nat (length bs) = 8) by (unfold bs; rewrite length_Z_to_le_bytes; reflexivity).
  assert (Lbs2 : Z.of_nat (length bs2) = 8) by (unfold bs2; rewrite length_Z_to_le_bytes; reflexivity).
  assert (HDI1 : DI (wbytes m1 (zw (SP + 152)) bs) (wbytes m (zw (SP + 152)) bs) X)
    by (eapply DI_st_topD; [eassumption | exact HDI | unfold DEFL_FR6a; lia | lia]).
  assert (HDI' : DI (wbytes (wbytes m1 (zw (SP + 152)) bs) (zw (SP + 32)) bs2)
                    (wbytes (wbytes m (zw (SP + 152)) bs) (zw (SP + 32)) bs2) X)
    by (eapply DI_st_topD; [eassumption | exact HDI1 | unfold DEFL_FR6a; lia | lia]).
  exists R, (wbytes (wbytes m (zw (SP + 152)) bs) (zw (SP + 32)) bs2),
    (wbytes (wbytes m1 (zw (SP + 152)) bs) (zw (SP + 32)) bs2).
  split; [exact Hms|].
  split; [apply agree_out_wbytes;
          [apply agree_out_wbytes; [apply agree_out_refl | lia | lia | apply sub_franges_here; lia]
          | lia | lia | apply sub_franges_here; lia]|].
  (* DeflStgA r2's item (f): the keep, from the same frame-only writes *)
  split; [apply KeepA6a.keep_of_agreeA;
          apply agree_out_wbytes;
          [apply agree_out_wbytes; [apply agree_out_refl | lia | lia | apply sub_franges_here; lia]
          | lia | lia | apply sub_franges_here; lia]|].
  split; [exact HDI'|].
  split; [rewrite (Hfr 3%bv eq_refl); reflexivity|]. split; [rewrite (Hfr 4%bv eq_refl); reflexivity|].
  split; [|split; [|exact I]].
  - assert (HB0 : 0 <= sp - 336) by lia. assert (HB1 : sp - 336 + 336 <= 2 ^ 64) by lia.
    split; [eapply AF_wbytes_topD;
            [eassumption | eapply AF_wbytes_topD; [eassumption | exact HAF | unfold DEFL_FR6a; lia | lia]
            | unfold DEFL_FR6a; lia | lia]|].
    split; [unfold FRMSD in *; unfold DEFL_FR6a in *; repeat split; frame_cells; apply HFRM|].
    split; [unfold SPLD in *; unfold DEFL_FR6a in *; repeat split; frame_cells; apply HSPL|].
    split; [split;
            [intros _; unfold SPLD176, DEFL_FR6a; split; frame_cells
            | intros _; unfold SPLD144, DEFL_FR6a in *; frame_cells; apply H144; reflexivity]|].
    eapply DI_heapD; [exact HKM | exact HDI'].
  - intros r v Hin. cbn [dreg_of app In] in Hin.
    repeat (destruct Hin as [Hin|Hin];
      [injection Hin as <- <-;
       lazymatch goal with |- getr _ ?c = _ =>
         first [ rewrite (Hfr c eq_refl); apply HREG; cbn [dreg_of app In]; tauto | reg1 HR Hfr ] end |]).
    destruct Hin.
Qed.

(** * crc32(0, Z_NULL, 0) from deflate()'s frame: the call writes only its 144-byte frame below SP, inside the window
    under deflate()'s frame, so DI and AF hold across it and every cell at or above SP is kept *)
Lemma crc0_call : forall R m1 m X (r : word),
  DI m1 m X -> AF m -> getr R 1 = r -> ret_ok r -> getr R 2 = zw SP -> getr R 11 = zw 0 ->
  exists R' M,
    mstepsF s6a_segs RNG (mkst R (zw A6A_CRC32) m s6a_rom) (mkst R' r M s6a_rom)
    /\ DI m1 M X /\ AF M /\ agree_out [(SP - CRC_FR6A, CRC_FR6A)] m M
    /\ getr R' 10 = zw 0 /\ getr R' 2 = zw SP
    /\ (forall r' : reg, reg_in r' ck_clob6a = false -> getr R' r' = getr R r').
Proof.
  intros R m1 m X r HDI HAF P1 Hret P2 P11.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _).
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  pose proof HDI as (HB & HRZ & HS3). pose proof HRZ as (_ & _ & _ & _ & _ & _ & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof HAF as (_ & _ & _ & _ & _ & _ & _ & _ & HSZ & _).
  unfold mapped in MF. unfold HIGHMEM_LO, DEFL_FR6a in *.
  assert (HZ0 : stk_shz0 s6a_segs m SP CRC_FR6A).
  { unfold stk_shz0, CRC_FR6A in *. eapply shz0_sub; [exact HSZ | lia | lia | lia | lia]. }
  destruct (CRCNF RNG m R SP r ltac:(unfold HIGHMEM_LO, CRC_FR6A; lia) ltac:(lia)
              ltac:(unfold CRC_FR6A; intros x Hx; apply MF; lia) (HROMI m HRD) HZ0 Hret P1 P2 P11
              FRi ltac:(unfold CRC_FR6A; eapply rng_sub; [exact FRf | lia | lia]))
    as (R' & M & Hms & A10 & A2 & Hfr & Hag & HG & _ & HZ1).
  assert (Hag' : agree_out [(SP - CRC_FR6A, CRC_FR6A)] m M).
  { apply (stk_out_tighten m M SP CRC_FR6A Hag HZ0 HZ1); unfold CRC_FR6A; lia. }
  exists R', M. split; [exact Hms|].
  split.
  { apply (DI_agree6a ROM mem S p zp ds flush ra sp K DEFL_FR6a HA m1 m M X _ HDI Hag').
    - intros x [Hx|[]]. cbn in Hx. unfold CRC_FR6A, DEFL_FR6a in *. lia.
    - intros x [Hx|[]]. cbn in Hx. apply MF. unfold CRC_FR6A in Hx. lia.
    - exact HG. }
  split.
  { apply (AF_agree_gen _ _ _ _ _ _ _ _ _ _ _ HA _ m M HAF Hag').
    - intros x [Hx|[]]. cbn in Hx. unfold SHB, HIGHMEM_LO, CRC_FR6A in *. lia.
    - intros x [Hx|[]]. cbn in Hx. unfold IMG6A_LO, IMG6A_HI, CRC_FR6A in *. lia. }
  split; [exact Hag'|]. split; [exact A10|]. split; [exact A2 | exact Hfr].
Qed.

(** * D_GZ, status 57: the GZIP test, then the call crc32(0, Z_NULL, 0) (+0x8a0 -> crc32, ra = +0x8c4) *)
Lemma gz57_pre : forall regs regs0 m1 m X,
  DI m1 m X -> AFD S p zp ds flush sp RNG K AHEAPa L st LB D_GZ m regs0 -> DREG D_GZ X regs ->
  ds_status X = GZIP_STATE ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs (dstg_pc D_GZ) m s6a_rom)
      (mkst R (zw A6A_CRC32)
         (wbytes (wbytes m (zw (SP + 152)) (Z_to_le_bytes 8 (S + 56))) (zw (SP + 32)) (Z_to_le_bytes 8 (S + 76)))
         s6a_rom)
    /\ getr R 1 = zw (AddrA.f_deflate + 0x8c8) /\ getr R 2 = zw SP /\ getr R 11 = zw 0
    /\ getr R 9 = zw strm /\ getr R 19 = zw (S + 56)
    /\ (forall r : reg, reg_in r [1; 9; 10; 11; 12; 19]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs regs0 m1 m X HDI HAFD HREG E57.
  destruct HAFD as (HAF & HFRM & HSPL & _ & HHP).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl.
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  pose proof HDI as (HB & HRZ & HS3). pose proof HRZ as (_ & _ & _ & _ & _ & _ & (HRC & HRD & HAG & MF & HGR) & HC).
  unfold mapped in MF.
  unfold HIGHMEM_LO, DEFL_FR6a, GZIP_STATE in *.
  dreg_at HREG (2%bv : reg) (sp - 336) R2. dreg_at HREG (27%bv : reg) S R27.
  dreg_at HREG (10%bv : reg) (ds_status X) R10. dreg_at HREG (13%bv : reg) (p_strm p) R13.
  dreg_at HREG (21%bv : reg) (S + 76) R21.
  rewrite E57 in R10.
  run_gen ([(10, ELit 57); (27, EVar 32%nat); (2, EVar 33%nat); (13, EVar 35%nat); (21, EAdd (EVar 32%nat) (ELit 76))])
    20%nat [false]
    ([] : list (option expr)) ([] : bounds) ([] : list Z).
  exists R. split;
    [match type of Hms with mstepsF _ _ _ (mkst _ ?w _ _) =>
       replace (zw A6A_CRC32) with w by (apply bv_eq; vm_compute; reflexivity) end; exact Hms|].
  split; [reg1 HR Hfr|]. split; [reg1 HR Hfr|]. split; [reg1 HR Hfr|]. split; [reg1 HR Hfr|]. split; [reg1 HR Hfr|].
  fr_weak Hfr.
Qed.

(** * After crc32: strm->adler := 0, put_byte 31 / 139 / 8, the gzhead load (+0x8c4 -> +0x9b0, the gzhead test) *)
Definition gzb_st (X : deflate_state) : deflate_state :=
  put_byte (put_byte (put_byte (set_strm X (cset_adler (ds_strm X) crc32_init)) 31) 139) 8.


(* a model fact about the pending count across the header's setters *)
(*     (2) (         , proof only): disjunction-free lia first, every 11-15 branch kept after it *)
Local Ltac lia_nd0 := repeat match goal with H : _ \/ _ |- _ => clear H end; lia.
Local Ltac lia_nd := first [ lia_nd0 | lia ].
(* the region band facts (HIGHMEM_LO literal) are not used by the frame disjointness goals (         ) *)
Local Ltac clear_band := repeat match goal with H : _ \/ _ |- _ =>
  match type of H with context [17594333495296] => clear H end end.
Local Ltac gzsc :=
  first [ reflexivity | (rewrite ?DeflateSetters.pending_put_byte, ?DeflateSetters.pending_set_strm, ?DeflateSetters.pending_set_status; lia_nd0) | (rewrite ?DeflateSetters.pending_put_byte, ?DeflateSetters.pending_set_strm, ?DeflateSetters.pending_set_status; clear_band; lia) | lia
        | rewrite ?DeflateSetters.pending_put_byte, ?DeflateSetters.pending_set_strm, ?DeflateSetters.pending_set_status;
          lia
        | vm_compute; reflexivity ].

(* a store's range inside ZRF (the state, the pending buffer, the stream) *)
Local Ltac in_zrf :=
  let x := fresh "x" in let Hx := fresh "Hx" in
  intros x Hx; unfold ZRF, ds6_SIZE, zsl_SIZE; cbn [in_franges]; rewrite ?length_Z_to_le_bytes in Hx; cbn in Hx; first [ (clear - Hx; lia) | lia_nd0 | (clear_band; lia) | lia ].

(* the side goals of a kit lemma, by shape: the Section's hypotheses, the walk's own fact, the arithmetic *)
Local Ltac kit_side :=
  lazymatch goal with
  | |- DKHA _ _ _ _ _ _ _ _ _ _ _ => exact HA
  | |- DKF _ _ _ _ _ _ _ => exact HF
  | |- DeflKit6a.DI _ _ _ _ _ _ _ _ _ _ _ _ => idtac
  | |- AF6a _ _ _ _ _ _ _ _ => idtac
  | |- FRMSD _ _ _ /\ _ => idtac
  | |- forall x, _ <= x < _ -> in_franges _ x => in_zrf
  | |- _ <= _ \/ _ <= _ => rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat]; first [ lia_nd0 | (clear_band; lia) | lia ]
  | |- _ => first [ (rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat]; lia_nd0) | gzsc | (rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat]; lia) ]
  end.

(* DI, AF and the frame cells across a chain of stores outside the frame *)
Local Ltac af_chain := repeat (eapply AF_wbytes_ZD; kit_side).
Local Ltac fr_chain := repeat (eapply frame_keep3D; kit_side).

(* the frame, the state, the pending buffer and the stream pairwise apart *)
Local Ltac aparts :=
  let A01 := fresh "A01" in let A05 := fresh "A05" in let A06 := fresh "A06" in
  let A15 := fresh "A15" in let A16 := fresh "A16" in let A56 := fresh "A56" in
  apartF 0%nat 1%nat A01; apartF 0%nat 5%nat A05; apartF 0%nat 6%nat A06;
  apartF 1%nat 5%nat A15; apartF 1%nat 6%nat A16; apartF 5%nat 6%nat A56.

Lemma gzb_blk : forall regs m1 m X (regs0 : bvmap 5 word),
  DI m1 m X -> AF m -> FRMSD sp m regs0 -> SPLD S p flush sp m -> SPLD176 S sp m ->
  getr regs 2 = zw SP -> getr regs 18 = zw 2147450880 -> getr regs 27 = zw S -> getr regs 9 = zw strm ->
  getr regs 10 = zw 0 -> getr regs 19 = zw (S + 56) -> getr regs 25 = zw (S + 40) ->
  getr regs 22 = zw ((S + 40) / 2 ^ 3 + 2147450880) ->
  0 <= ds_pending X -> ds_pending X + 3 <= ds_lit_bufsize ds * 4 -> 0 <= ds_gzhead X < 2 ^ 64 ->
  exists R M,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate + 0x8c8)) : word) m s6a_rom)
      (mkst R ((waddr! (AddrA.f_deflate + 0x9b4)) : word) M s6a_rom)
    /\ DI m1 M (gzb_st X) /\ AF M /\ (FRMSD sp M regs0 /\ SPLD S p flush sp M /\ SPLD176 S sp M)
    /\ getr R 11 = zw (ds_gzhead X) /\ getr R 10 = zw (S + 16) /\ getr R 13 = zw strm
    /\ getr R 14 = zw ((S + 16) / 2 ^ 3 + 2147450880) /\ getr R 15 = zw ((S + 56) / 2 ^ 3 + 2147450880)
    /\ (forall r : reg, reg_in r [9; 10; 11; 12; 13; 14; 15; 26]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X regs0 HDI HAF HFRM HSPL H176 P2 P18 P27 P9 P10 P19 P25 P22 Hp0 Hp3 Hgz.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl.
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  pose proof HDI as (HB & HRZ & HS3). pose proof HRZ as (_ & _ & _ & _ & _ & _ & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & _ & _ & _ & _ & MS & MP & _).
  pose proof (ds6a_pending _ _ _ _ Hsc) as C40. pose proof (ds6a_pending_buf _ _ _ _ Hsc) as C16.
  pose proof (ds6a_gzheadD _ _ _ _ Hsc) as C56.
  pose proof HSPL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Q240).
  unfold cell in C40, C16, C56, Q240.
  pose proof HAF as (RTC & SSS & _ & _ & _ & SPB & SST & _). unfold ds6_SIZE, zsl_SIZE in SSS, SST.
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 6 ltac:(lia)) as T6. unfold ZRF, zsl_SIZE in T6. cbn [nth fst snd] in T6.
  pose proof (fun x Hx => HGR x (T6 x Hx)) as MZm. cbv beta in MZm. clear T6.
  pose proof (DeflKitA6a.regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (A0 & A1 & _ & _ & _ & A5 & A6 & _).
  unfold amem_rng, SHB, HIGHMEM_LO, ds6_SIZE, zsl_SIZE in A0, A1, A5, A6.
  unfold mapped, ds6_SIZE, dsl_SIZE in MF, MS, MP. unfold HIGHMEM_LO, DEFL_FR6a in *.
  run_gen ([(2, EVar 33%nat); (18, ELit 2147450880); (27, EVar 32%nat); (9, EVar 35%nat); (10, ELit 0);
            (19, EAdd (EVar 32%nat) (ELit 56)); (25, EAdd (EVar 32%nat) (ELit 40));
            (22, EAdd (EShr (EAdd (EVar 32%nat) (ELit 40)) 3) (ELit 2147450880))]) 80%nat
    [true; true; true; true; true; true; true]
    [RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 37%nat);
     RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (EVar 38%nat)]
    [(36%nat, 2 ^ 63); (37%nat, 2 ^ 63); (38%nat, 2 ^ 64)] [ds_pending X; p_pending_buf p; ds_gzhead X].
  all: lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-GZB" g; fail end.
  exists R. eexists. split; [exact Hms|].
  aparts.
  split.
  { unfold gzb_st.
    do 3 (eapply DI_put_byteD; kit_side).
    eapply DI_st_adlerD; first [exact HA | exact HDI | reflexivity | unfold crc32_init; lia]. }
  split; [af_chain; exact HAF|].
  split; [fr_chain; exact (conj HFRM (conj HSPL H176))|].
  split; [reg1 HR Hfr|]. split; [reg1 HR Hfr|]. split; [reg1 HR Hfr|]. split; [reg1 HR Hfr|]. split; [reg1 HR Hfr|].
  fr_weak Hfr.
Qed.

End Walk.
End FXG.
