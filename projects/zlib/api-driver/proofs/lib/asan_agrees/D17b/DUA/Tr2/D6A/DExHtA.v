(*            (shared C5               , rules               ):                          ,                 11-15 text                   (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* reloc14 b92baf7759fccc43270a487135389588 *)
(* pc-inflate            (ASan deflate(), census rows 6 / 7 / 9;           item 2): the three test-and-branch stage
   cases of deflate()'s header part, stg_id, no store. Against DeflStgA r2 and DeflChainA's ST_EX0 / ST_EXT / ST_HT (the
   premises as DeflTopA.dparts_at states them). Template: unit-d's DGzA_1.gz0_stg. NEW.
   zlib 1.4 (mmap-port           ; a14.dis, deflate        , frame 336;        's DeflStgA         ):
   - D_EX (+0x10fc): `li a2,69; bne a0,a2,+0x149c`, a0 = the status the stage before left; status <> 69 -> +0x149c
     `ld a0,176(sp)` (shadow of S + 8) -> D_HT (+0x14a0); status = 69 falls through to D_EXB (+0x1104).
   - D_HT (+0x14a0): the status's shadow byte test (`lb a0,0(a0); beqz a0,..`), `ld a0,184(sp)` (S + 8), the status
     load `lw a0,0(a0)`, then `beq 103 -> +0x1f40; beq 91 -> +0x1abc; ld s5,32(sp); bne 73 -> +0x2108;
     j +0x1620`. 1.3.1: +0x10ec / +0x14ac, S + 8 in s1 and its shadow in s10. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require LiaFastL.   (*             speed edition:      step 3, LAST import, text-local *)
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.   (*      step 3 (LiaFastL ed.4: liafast_deps keeps the Section dependencies) *)
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*      step 1 *)
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac symex_read_hook ::= sh_rd.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(* D_EX's stops: its two exits (D_EXB, D_HT) and the epilogue *)
Definition dxCA : cfg :=
  CFG [] [] [EVar 1%nat]
      [(addr! (AddrA.f_deflate + 0x1104)); (addr! (AddrA.f_deflate + 0x14a0)); (addr! (AddrA.f_deflate + 0x29d0))] [].

(* D_HT's stops: its four exits (HCRC, COMMENT, NAME, the block part) and the epilogue *)
Definition dhCA : cfg :=
  CFG [] [] [EVar 1%nat]
      [(addr! (AddrA.f_deflate + 0x1f40)); (addr! (AddrA.f_deflate + 0x1abc)); (addr! (AddrA.f_deflate + 0x1620));
       (addr! (AddrA.f_deflate + 0x2108)); (addr! (AddrA.f_deflate + 0x29d0))] [].

Definition dxVBA : bounds := [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 6); (35%nat, 2 ^ 63)].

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
Let HH : DKH ROM mem S p zp ds flush ra sp K DEFL_FR6a := dka_h _ _ _ _ _ _ _ _ _ _ _ HA.
Local Abbreviation DI := (DeflKit6a.DI ROM mem S p zp ds sp K DEFL_FR6a).
Local Abbreviation STMT := (dstg_stmtA ROM mem S p zp ds flush sp RNG K AHEAPa L st LB).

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

(*             (C5 relabel): r2's shadow bounds are shadow_of terms over AddrA numerals (11-15 had literals); lia
   cannot read the Z.shiftr inside shadow_of, so each closed term is computed first *)
Local Ltac shadow_num :=
  repeat match goal with |- context [shadow_of ?x] =>
    let v := eval vm_compute in (shadow_of x) in change (shadow_of x) with v end.
(*            's                 (    , proof only; applied here by            ): keep only the Z-arithmetic facts
   before a whole-context Z.div_mod_to_equations (           's Ltac profile: 72 percent of InitBlk6a's run-320 sentence
   was that tactic generalizing every division in the context). The 11-15 tactics stay as the fallback of each first [..]. *)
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
  shadow_num;
  first [ (repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
           keep_arith; Z.div_mod_to_equations; lia)
        | (repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
           Z.div_mod_to_equations; lia) ].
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
            | intros; first [apply Z.mod_pos_bound; lia | lia]
            | first [ (keep_arith; change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia)
                    | (change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia) ]
            | symexF_acc ].

Local Ltac run_gen cfg0 pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dxVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  let C := eval vm_compute in cfg0 in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF s6a_segs C fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

(* the registers at an entry, one In fact each *)
Local Ltac dreg_at HREG r v H := pose proof (HREG r v ltac:(cbn [dreg_of app In]; tauto)) as H.

(* the post of a walk with no store: the memories, DI, the frame and the heap as at the entry; the next entry's
   registers are the entry's where the walk does not write them, else the run's value (zlib 1.4: D_EX loads a0 =
   shadow(S + 8) from SP + 176 for D_HT, D_HT loads s5 = S + 76 from SP + 32 on its way to NAME / the block part).
   AFD's frame conjunct at 1.4 is (dhdr -> SPLD176) /\ (d144 -> SPLD144); both hold at D_EX and D_HT *)
Local Ltac post_nostore HDI HAF HFRM HSPL H176 HHP HREG HR Hfr Hms :=
  lazymatch goal with |- exists R M m1', _ =>
  lazymatch type of Hms with mstepsF _ _ _ (mkst ?R _ ?M _) =>
  lazymatch type of HDI with DeflKit6a.DI _ _ _ _ _ _ _ _ _ ?m1 _ _ =>
    exists R, M, m1;
    split; [exact Hms|];
    split; [apply agree_out_refl|];
    split; [apply KeepA6a.keep_of_agreeA; apply agree_out_refl|];
    split; [exact HDI|];
    split; [rewrite (Hfr 3%bv eq_refl); reflexivity|]; split; [rewrite (Hfr 4%bv eq_refl); reflexivity|];
    split; [|split; [|exact I]];
    [ split; [exact HAF|]; split; [exact HFRM|]; split; [exact HSPL|];
      split; [split; intros _; [apply (proj1 H176) | apply (proj2 H176)]; reflexivity|];
      exact HHP
    | let r := fresh "r" in let v := fresh "v" in let Hin := fresh "Hin" in
      intros r v Hin; cbn [dreg_of app In] in Hin;
      repeat (destruct Hin as [Hin|Hin];
        [injection Hin as <- <-;
         lazymatch goal with |- getr _ ?c = _ =>
           first [ rewrite (Hfr c eq_refl); apply HREG; cbn [dreg_of app In];
                   (*             speed (   ): tauto over a cleared context first (99 % of post_nostore was tauto over
                      the whole walk context), the 11-15 full-context tauto as the fallback *)
                   first [ (let X := fresh "X" in pose proof I as X; clear - X; tauto) | tauto ]
                 | let Ax := fresh "Ax" in symex_reg HR c as Ax; rewrite Ax;
                   rewrite ?szwrap32_small by lia; first [reflexivity | f_equal; lia] ] end |]);
      destruct Hin ]
  end end end.

(* a spill read whose value is a shadow address: its bound goes through the division (DStA6a_X's spill_rd) *)
Local Ltac spill_rdD :=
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

(* SPLD's thirteen cells (zlib 1.4, DeflStgA's order) *)
Local Ltac open_spld HSPL :=
  let L96 := fresh "L96" in let L104 := fresh "L104" in let L112 := fresh "L112" in let L120 := fresh "L120" in
  let L160 := fresh "L160" in let L168 := fresh "L168" in let L176 := fresh "L176" in let L184 := fresh "L184" in
  let L192 := fresh "L192" in let L200 := fresh "L200" in let L208 := fresh "L208" in let L216 := fresh "L216" in
  let L224 := fresh "L224" in
  pose proof HSPL as (L96 & L104 & L112 & L120 & L160 & L168 & L176 & L184 & L192 & L200 & L208 & L216 & L224);
  unfold cell in L96, L104, L112, L120, L160, L168, L176, L184, L192, L200, L208, L216, L224.

(** * D_EX, status <> 69: the EXTRA test jumps to the header tests; zlib 1.4: through +0x149c, which loads a0 =
    shadow(S + 8) from SP + 176 for D_HT (+0x14a0) *)
Lemma ex0_stg : STMT D_EX (fun X => ds_status X <> EXTRA_STATE /\ P_STA X) stg_id (fun _ => D_HT) (fun _ _ => True).
Proof.
  intros regs regs0 m1 m X HDI HAFD HREG (Ns & Hst). unfold P_STA in Hst. unfold EXTRA_STATE in Ns.
  cbn [stg_id fst snd].
  destruct HAFD as (HAF & HFRM & HSPL & H176 & HHP).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl. pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  open_spld HSPL.
  unfold HIGHMEM_LO, DEFL_FR6a in *.
  dreg_at HREG (2%bv : reg) (sp - 336) R2. dreg_at HREG (27%bv : reg) S R27.
  dreg_at HREG (10%bv : reg) (ds_status X) R10.
  run_gen dxCA ([(10, EVar 36%nat); (27, EVar 32%nat); (2, EVar 33%nat)]) 6%nat [true]
    ([RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 8)) 3) (ELit 2147450880))] : list (option expr))
    [(36%nat, 2 ^ 31)] [ds_status X].
  all: try solve [spill_rdD].
  post_nostore HDI HAF HFRM HSPL H176 HHP HREG HR Hfr Hms.
Qed.

(** * D_EX, status = 69: the EXTRA test falls through to EXTRA's body *)
Lemma ext_stg : STMT D_EX (fun X => ds_status X = EXTRA_STATE /\ True) stg_id (fun _ => D_EXB) (fun _ _ => True).
Proof.
  intros regs regs0 m1 m X HDI HAFD HREG (E69 & _). unfold EXTRA_STATE in E69.
  cbn [stg_id fst snd].
  destruct HAFD as (HAF & HFRM & HSPL & H176 & HHP).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl. pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  unfold HIGHMEM_LO, DEFL_FR6a in *.
  dreg_at HREG (2%bv : reg) (sp - 336) R2. dreg_at HREG (27%bv : reg) S R27.
  dreg_at HREG (10%bv : reg) (ds_status X) R10. rewrite E69 in R10.
  run_gen dxCA ([(10, ELit 69); (27, EVar 32%nat); (2, EVar 33%nat)]) 6%nat [false] ([] : list (option expr))
    ([] : bounds) ([] : list Z).
  all: try solve [spill_rdD].
  post_nostore HDI HAF HFRM HSPL H176 HHP HREG HR Hfr Hms.
Qed.

(** * D_HT (zlib 1.4, a0 = shadow(S + 8)): the status's shadow byte (zero: the state's shadow, AF), S + 8 from SP + 184,
    the status, then the three tests; on the way to NAME / the block part s5 = S + 76 from SP + 32 (+0x14c8) *)
Lemma ht_stg : STMT D_HT (fun X => ds_status X <> EXTRA_STATE /\ P_STA X) stg_id nx_ht (fun _ _ => True).
Proof.
  intros regs regs0 m1 m X HDI HAFD HREG (_ & Hst). unfold P_STA in Hst.
  cbn [stg_id fst snd].
  destruct HAFD as (HAF & HFRM & HSPL & H176 & HHP).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl. pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  pose proof HDI as (HB & HRZ & HS3). pose proof HRZ as (_ & _ & _ & _ & _ & _ & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & _ & _ & _ & _ & MS & MP & _).
  pose proof (ds6a_status _ _ _ _ Hsc) as C8. unfold cell in C8.
  pose proof HAF as (_ & SSS & _). unfold ds6_SIZE in SSS.
  pose proof (DeflKitA6a.regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (A0 & A1 & _).
  unfold amem_rng, SHB, HIGHMEM_LO, ds6_SIZE, zsl_SIZE in A0, A1.
  unfold mapped, ds6_SIZE, dsl_SIZE in MF, MS, MP. unfold HIGHMEM_LO, DEFL_FR6a in *.
  open_spld HSPL.
  pose proof (proj1 H176 eq_refl) as (L152 & L32). unfold cell in L152, L32.
  unfold DEFL_FR6a in *.
  dreg_at HREG (2%bv : reg) (sp - 336) R2. dreg_at HREG (27%bv : reg) S R27.
  dreg_at HREG (10%bv : reg) ((S + 8) / 2 ^ 3 + 2147450880) R10.
  unfold nx_ht, HCRC_STATE, COMMENT_STATE, NAME_STATE.
  destruct (Z.eqb_spec (ds_status X) 103) as [E1|N1];
    [|destruct (Z.eqb_spec (ds_status X) 91) as [E2|N2];
      [|destruct (Z.eqb_spec (ds_status X) 73) as [E3|N3]]].
  - run_gen dhCA ([(2, EVar 33%nat); (27, EVar 32%nat);
                   (10, EAdd (EShr (EAdd (EVar 32%nat) (ELit 8)) 3) (ELit 2147450880))]) 10%nat [true; true]
      [RVal (ELit 0); RVal (EAdd (EVar 32%nat) (ELit 8)); RVal (EVar 36%nat)] [(36%nat, 2 ^ 31)] [ds_status X].
    all: try solve [spill_rdD].
    post_nostore HDI HAF HFRM HSPL H176 HHP HREG HR Hfr Hms.
  - run_gen dhCA ([(2, EVar 33%nat); (27, EVar 32%nat);
                   (10, EAdd (EShr (EAdd (EVar 32%nat) (ELit 8)) 3) (ELit 2147450880))]) 10%nat [true; false; true]
      [RVal (ELit 0); RVal (EAdd (EVar 32%nat) (ELit 8)); RVal (EVar 36%nat)] [(36%nat, 2 ^ 31)] [ds_status X].
    all: try solve [spill_rdD].
    post_nostore HDI HAF HFRM HSPL H176 HHP HREG HR Hfr Hms.
  - run_gen dhCA ([(2, EVar 33%nat); (27, EVar 32%nat);
                   (10, EAdd (EShr (EAdd (EVar 32%nat) (ELit 8)) 3) (ELit 2147450880))]) 14%nat
      [true; false; false; false]
      [RVal (ELit 0); RVal (EAdd (EVar 32%nat) (ELit 8)); RVal (EVar 36%nat); RVal (EAdd (EVar 32%nat) (ELit 76))]
      [(36%nat, 2 ^ 31)] [ds_status X].
    all: try solve [spill_rdD].
    post_nostore HDI HAF HFRM HSPL H176 HHP HREG HR Hfr Hms.
  - run_gen dhCA ([(2, EVar 33%nat); (27, EVar 32%nat);
                   (10, EAdd (EShr (EAdd (EVar 32%nat) (ELit 8)) 3) (ELit 2147450880))]) 14%nat
      [true; false; false; true]
      [RVal (ELit 0); RVal (EAdd (EVar 32%nat) (ELit 8)); RVal (EVar 36%nat); RVal (EAdd (EVar 32%nat) (ELit 76))]
      [(36%nat, 2 ^ 31)] [ds_status X].
    all: try solve [spill_rdD].
    post_nostore HDI HAF HFRM HSPL H176 HHP HREG HR Hfr Hms.
Qed.

End Walk.
End FXG.
