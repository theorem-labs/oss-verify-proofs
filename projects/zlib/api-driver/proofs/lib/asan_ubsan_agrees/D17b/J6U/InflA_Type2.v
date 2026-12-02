(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog ZIface InflateState InflateFast InflateArms Inflate InflateInv InflateInvKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require ISLayout InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require IS6 InflRod6 InflCtx6 InflArmLib6.

Module InflA_Type.
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatSim OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.SeqExec OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StoreOk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Hoare OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StepTac.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.RomRead.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Prog OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inflate OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInvKit.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Segs6u.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.ISLayout OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InflMem.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.IS6 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflRod6 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflCtx6 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     (             ;          step 1): no cleanup pass in lia *)
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
(*           (    , ENGINE rows, text-local): E1/SymEx2Tac's symex with its side goals LEFT OPEN (the same normalisations,
   no symex_auto), so that the caller proves them one per sentence; the engine itself is unchanged. *)
Local Ltac symexS segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 ms R HR Hfr Hms :=
  symex_closed C; symex_closed dirs; symex_closed rds; symex_closed pins; symex_closed vbx;
  symex_closed decl;
  lazymatch ms with
  | mkst ?regs ?pcw ?mem ?rom =>
    let pcz := lazymatch pcw with
               | zw ?z => z | Z_to_bv 64 ?z => z
               | _ => StepTac.vm_eval (bv_unsigned pcw) end in
    let nv := symex_len pvals in
    let sok := symex_decl2 segs C fuel dirs rds pins vbx decl nv pcz in
    let ss0 := constr:(entry_state pcz pins vbx nv sok) in
    let res := eval vm_compute in (run segs C fuel true dirs rds ss0 []) in
    lazymatch res with
    | (?ss1, ?scs) =>
      let scsr := eval vm_compute in (rev scs) in
      let EE := constr:(mkE regs (pvals ++ rvals) F1 F2) in
      let Hsc := fresh "Hsc" in
      let Hpins := fresh "Hpins" in
      let Hvb := fresh "Hvb" in
      let Hfb := fresh "Hfb" in
      let Hsok := fresh "Hsok" in
      let Hinv := fresh "Hinv" in
      assert (Hsc : scs_denot segs mem EE scsr);
      [ unfold scs_denot;
        repeat first [ apply Forall_nil | apply Forall_cons ];
        symex_cbn
      | let Hsc0 := fresh "Hsc0" in
        assert (Hsc0 : scs_denot segs mem EE scs)
          by (unfold scs_denot in Hsc |- *; apply Forall_of_rev; exact Hsc);
        clear Hsc; rename Hsc0 into Hsc;
        assert (Hpins : pins_ok EE regs pins);
        [ cbn [pins_ok];
          repeat match goal with
                 | |- context [reg_of_nat (Z.to_nat ?z)] =>
                     let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
                     change (reg_of_nat (Z.to_nat z)) with n
                 end;
          symex_cbn;
          repeat match goal with |- _ /\ _ => split end; try exact I
        | assert (Hvb : vb_goals EE vbx);
          [ cbn [vb_goals]; symex_cbn;
            repeat match goal with |- _ /\ _ => split end; try exact I
          | let fbv := eval vm_compute in (c_fb C) in
            assert (Hfb : fb_goals EE fbv);
            [ cbn [fb_goals]; symex_cbn;
              repeat match goal with |- _ /\ _ => split end; try exact I;
              try (intros; symex_cbn; solve [auto | split; auto | lia])
            | assert (Hsok : rg_goals segs mem EE sok);
              [ cbn [rg_goals];
                repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
                unfold rg_goal; cbn [fst snd]; symex_cbn;
                repeat match goal with
                       | |- context [Z.to_nat ?e] =>
                           let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
                       end
              | destruct (symex_sound segs C fuel dirs rds pins vbx sok regs pvals rvals F1 F2 pcz pcw mem rom
                          ss1 scs
                          ltac:(vm_compute; reflexivity)
                          ltac:(reflexivity)
                          ltac:(first [ reflexivity | apply bv_eq; vm_compute; reflexivity ])
                          Hsc Hpins Hvb Hfb Hsok)
                as (R & HR & Hfr & Hinv & Hms);
              clear Hsc Hpins Hvb Hfb Hsok;
              let ch := eval vm_compute in (changed (sr_pins pins sr_id) (s_regs ss1)) in
              change (changed (sr_pins pins sr_id) (s_regs ss1)) with ch in Hfr;
              cbn [s_regs s_pc s_log] in HR, Hms, Hinv;
              symex_cbn_in Hms; symex_pc_lit_in Hms
            ] ] ] ] ]
    end
  end.
Local Ltac arm_symexPS P C fuel dirs rds xpins xvb v r xvals rvals Fam ms R HR Hfr Hms :=
  let pins := eval vm_compute in (P ++ xpins) in
  let vb := eval vm_compute in (arm_vb ++ xvb) in
  let pv := eval cbn [arm_pvals app] in (arm_pvals v r ++ xvals) in
  symexS s6u_segs C fuel dirs rds pins vb NoRegions pv rvals Fam F0' ms R HR Hfr Hms.
Local Ltac arm_symexS C fuel dirs rds xpins xvb v r xvals rvals Fam ms R HR Hfr Hms :=
  arm_symexPS arm_pins C fuel dirs rds xpins xvb v r xvals rvals Fam ms R HR Hfr Hms.
Local Ltac st_eq :=
  first [ lazymatch goal with |- ?f ?l = ?f ?r => generalize r; clear; intros X; destruct X; reflexivity end
        | reflexivity ].
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition r_drop3 (r : iregs) : iregs := irset_bits (irset_hold r (ir_hold r / 2 ^ 3)) (ir_bits r - 3).

(* [comment removed for export] *)
Definition typedo_B (flush : Z) (w : iw) : ares unit :=
  let s := w_s w in let c := w_c w in let r := w_r w in
  let v := ir_hold r mod 2 ^ 1 in
  let t := (ir_hold r / 2 ^ 1) mod 2 ^ 2 in
  let s1 := iset_last s v in
  if t =? 0 then ARun tt (mkW (iset_mode s1 STORED) c (r_drop3 r))
  else if t =? 1 then
    (if flush =? Z_TREES then ALeave (mkW (iset_mode (fixedtables s1) LEN_) c (r_drop3 r))
     else ARun tt (mkW (iset_mode (fixedtables s1) LEN_) c (r_drop3 r)))
  else if t =? 2 then ARun tt (mkW (iset_mode s1 TABLE) c (r_drop3 r))
  else ARun tt (mkW (iset_mode s1 BAD) (icset_msg c MSG_invalid_block_type) (r_drop3 r)).

(* [comment removed for export] *)
Lemma arm_TYPEDO_run : forall flush s c r s1 c1 r1,
  is_last s = 0 ->
  NEEDBITS 3 (mkW s c r) = ARun tt (mkW s1 c1 r1) ->
  3 <= ir_bits r1 < 64 -> 0 <= ir_hold r1 < 2 ^ ir_bits r1 ->
  arm_TYPEDO ivar_16 flush (mkW s c r) = typedo_B flush (mkW s1 c1 r1).
Proof.
  intros flush s c r s1 c1 r1 Hlast HN Hb Hh.
  assert (E1 : wrap32 (ir_bits r1 - 1) = ir_bits r1 - 1) by (apply wrap32_id; lia).
  assert (E2 : wrap32 (ir_bits r1 - 1 - 2) = ir_bits r1 - 3) by (rewrite wrap32_id by lia; lia).
  assert (E3 : Z.shiftr (ir_hold r1 / 2 ^ 1) 2 = ir_hold r1 / 2 ^ 3).
  { rewrite Z.shiftr_div_pow2 by lia. rewrite Z.div_div by lia. reflexivity. }
  assert (E4 : Z.shiftr (ir_hold r1) 1 = ir_hold r1 / 2 ^ 1) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (B1 : BITSv (ir_hold r1) 1 = ir_hold r1 mod 2 ^ 1) by (rewrite BITSv_land, Z.land_ones by lia; reflexivity).
  assert (B2 : BITSv (ir_hold r1 / 2 ^ 1) 2 = (ir_hold r1 / 2 ^ 1) mod 2 ^ 2) by (rewrite BITSv_land, Z.land_ones by (first [apply Z.div_pos; lia | lia]); reflexivity).
  unfold arm_TYPEDO. mstep1 (@gs_eq inflate_state). rewrite Hlast. cbn [Z.eqb negb].
  rewrite abind_run, HN.
  mstep1 BITS_eq. mstep1 us_eq. mstep1 DROPBITS_eq. irnorm. rewrite E1, E4. mstep1 BITS_eq. irnorm. rewrite B1, B2.
  unfold typedo_B, r_drop3. irnorm.
  destruct ((ir_hold r1 / 2 ^ 1) mod 2 ^ 2 =? 0) eqn:T0.
  { rewrite abind_run. rewrite abind_run. rewrite set_mode_eq. cbv beta iota. rewrite aret_eq. rewrite DROPBITS_eq. irnorm. rewrite E3, E2. reflexivity. }
  destruct ((ir_hold r1 / 2 ^ 1) mod 2 ^ 2 =? 1) eqn:T1.
  { rewrite abind_run. rewrite abind_run. rewrite us_eq. cbv beta iota. rewrite abind_run. rewrite set_mode_eq. cbv beta iota. cbn [iv_flush_exits ivar_16 andb].
    destruct (flush =? Z_TREES).
    - rewrite abind_run, DROPBITS_eq. cbv beta iota. rewrite aleave_eq. irnorm. rewrite E3, E2. reflexivity.
    - rewrite aret_eq. rewrite DROPBITS_eq. irnorm. rewrite E3, E2. reflexivity. }
  destruct ((ir_hold r1 / 2 ^ 1) mod 2 ^ 2 =? 2) eqn:T2.
  { rewrite abind_run. rewrite abind_run. rewrite set_mode_eq. cbv beta iota. rewrite aret_eq. rewrite DROPBITS_eq. irnorm. rewrite E3, E2. reflexivity. }
  rewrite abind_run. rewrite abind_run. rewrite go_bad_eq. cbv beta iota. rewrite aret_eq. rewrite DROPBITS_eq. irnorm. rewrite E3, E2. reflexivity.
Qed.

Lemma arm_TYPEDO_leave : forall flush s c r w1,
  is_last s = 0 -> NEEDBITS 3 (mkW s c r) = ALeave w1 ->
  arm_TYPEDO ivar_16 flush (mkW s c r) = ALeave w1.
Proof.
  intros flush s c r w1 Hlast HN.
  unfold arm_TYPEDO. mstep1 (@gs_eq inflate_state). rewrite Hlast. cbn [Z.eqb negb].
  rewrite abind_run, HN. reflexivity.
Qed.

Lemma arm_TYPEDO_last : forall flush s c r,
  is_last s <> 0 ->
  arm_TYPEDO ivar_16 flush (mkW s c r)
  = ARun tt (mkW (iset_mode s CHECK) c
                 (irset_bits (irset_hold r (Z.shiftr (ir_hold r) (Z.land (ir_bits r) 7))) (wrap32 (ir_bits r - Z.land (ir_bits r) 7)))).
Proof.
  intros flush s c r Hlast.
  unfold arm_TYPEDO. mstep1 (@gs_eq inflate_state). rewrite (proj2 (Z.eqb_neq _ _) Hlast). cbn [negb].
  mstep1 BYTEBITS_eq. rewrite set_mode_eq. reflexivity.
Qed.

(* [comment removed for export] *)
Lemma NEEDBITS3_eq : forall s c r,
  0 <= ir_bits r < 64 ->
  NEEDBITS 3 (mkW s c r)
  = if ir_bits r <? 3 then
      (if ir_have r =? 0 then ALeave (mkW s c r) else ARun tt (mkW s c (pullr c r)))
    else ARun tt (mkW s c r).
Proof.
  intros s c r Hb. unfold NEEDBITS. rewrite NEEDBITS_k_S.
  destruct (ir_bits r <? 3) eqn:E; [|reflexivity]. destruct (ir_have r =? 0); [reflexivity|].
  apply NEEDBITS_k_done. unfold pullr. cbn [ir_bits]. apply Z.ltb_lt in E. rewrite wrap32_id by lia. lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition ilT : cfg := ilSx [(addr! (AddrU.f_inflate + 0x64c))] [AV (EAdd (EVar 43%nat) (EVar 44%nat)) 0 1 0 (EVar 44%nat)].

Section ArmTYPE.

  (* [comment removed for export] *)
  Definition JREG (v : icv) (w : iw) (R : bvmap 5 word) : Prop :=
    let r := w_r w in
    LFIX v R /\ getr R 23 = zw (ir_have r) /\ getr R 9 = zw (cv_P0 v + ir_put r)
    /\ getr R 25 = zw (ir_hold r) /\ getr R 19 = zw (ir_bits r)
    /\ getr R 26 = zw (cv_I0 v + ir_next r).

  (* [comment removed for export] *)
  Lemma typedo_A : forall v s c r R M,
    ictx v -> ENTRY v (mkW s c r) R M -> pinvc (cv_NI v) (cv_NO v) (cv_WN v) (cv_TOT0 v) (mkW s c r) -> is_last s = 0 ->
    exists R1,
      match NEEDBITS 3 (mkW s c r) with
      | ARun _ w1 =>
          msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x5ec))) M s6u_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x64c))) M s6u_rom)
          /\ JREG v w1 R1 /\ 3 <= ir_bits (w_r w1) /\ RINV (cv_NI v) (cv_NO v) (w_r w1)
          /\ w_s w1 = s /\ w_c w1 = c /\ ir_put (w_r w1) = ir_put r /\ ir_left (w_r w1) = ir_left r
          /\ ir_out (w_r w1) = ir_out r /\ ir_in (w_r w1) = ir_in r /\ ir_ret (w_r w1) = ir_ret r
      | ALeave w1 =>
          msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x5ec))) M s6u_rom) (mkst R1 (Z_to_bv 64 pc6_leave) M s6u_rom)
          /\ w1 = mkW s c r /\ LREG_leave v (mkW s c r) R1
      | ARet _ _ => False
      end.
  Proof.
    intros v s c r R M C HE HP Hlast. destruct HE as (HM & HRC & HX & (HF & HV & G26)).
    arm_begin C HM HRC HX HF HV HP.
    pose proof (is6_last_h _ _ _ _ Msc) as C12. rewrite Hlast in C12.
    rewrite NEEDBITS3_eq by exact Rbits.
    destruct (Z.ltb_spec (ir_bits r) 3) as [Hb3|Hb3].
    - destruct (Z.eq_dec (ir_have r) 0) as [Hh0|Hh0].
      + (* [comment removed for export] *)
        rewrite (proj2 (Z.eqb_eq _ _) Hh0).
        arm_symexS ilT 12%nat [true; false; false] [RVal (ELit 0); RVal (EVar 45%nat); RVal (EVar 35%nat)] (@nil (Z * expr)) [(45%nat, 2 ^ 64)] v r [ir_ret r mod 2 ^ 64] NoVals F0
          (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x5ec))) M s6u_rom) R1 HR1 Hfr Hms.
        50: (symex_auto; try arm_side).
        49: (symex_auto; try arm_side).
        48: (symex_auto; try arm_side).
        47: (symex_auto; try arm_side).
        46: (symex_auto; try arm_side).
        45: (symex_auto; try arm_side).
        44: (symex_auto; try arm_side).
        43: (symex_auto; try arm_side).
        42: (symex_auto; try arm_side).
        41: (symex_auto; try arm_side).
        40: (symex_auto; try arm_side).
        39: (symex_auto; try arm_side).
        38: (symex_auto; try arm_side).
        37: (symex_auto; try arm_side).
        36: (symex_auto; try arm_side).
        35: (symex_auto; try arm_side).
        34: (symex_auto; try arm_side).
        33: (symex_auto; try arm_side).
        32: (symex_auto; try arm_side).
        31: (symex_auto; try arm_side).
        30: (symex_auto; try arm_side).
        29: (symex_auto; try arm_side).
        28: (symex_auto; try arm_side).
        27: (symex_auto; try arm_side).
        26: (symex_auto; try arm_side).
        25: (symex_auto; try arm_side).
        24: (symex_auto; try arm_side).
        23: (symex_auto; try arm_side).
        22: (symex_auto; try arm_side).
        21: (symex_auto; try arm_side).
        20: (symex_auto; try arm_side).
        19: (symex_auto; try arm_side).
        18: (symex_auto; try arm_side).
        17: (symex_auto; try arm_side).
        16: (symex_auto; try arm_side).
        15: (symex_auto; try arm_side).
        14: (symex_auto; try arm_side).
        13: (symex_auto; try arm_side).
        12: (symex_auto; try arm_side).
        11: (symex_auto; try arm_side).
        10: (symex_auto; try arm_side).
        9: (symex_auto; try arm_side).
        8: (symex_auto; try arm_side).
        7: (symex_auto; try arm_side).
        6: (symex_auto; try arm_side).
        5: (symex_auto; try arm_side).
        4: (symex_auto; try arm_side).
        3: (symex_auto; try arm_side).
        2: (symex_auto; try arm_side).
        1: (symex_auto; try arm_side).
        exists R1. split; [by_run Hms|]. split; [reflexivity|].
        symex_reg HR1 (27%bv : reg) as G26'.
        unfold LREG_leave, LVARS, INF_FRAME; cbn [w_r]. regs_via Hfr. rewrite G26'. apply zw_neg_mod.
      + (* [comment removed for export] *)
        rewrite (proj2 (Z.eqb_neq _ _) Hh0).
        assert (Hby : 0 <= arr_get (ic_input c) (ir_next r) < 256) by (apply Cinb; clear - Hh0 Rnx0 Rhv0 Rnh; lia).
        pose proof (cells_bmod _ _ _ _ Minp Cinb) as Hin0.
        pose proof (fun j (_ : 0 <= j < cv_NI v) => bmod_range (arr_get (ic_input c)) j) as Hinr.
        arm_symexS ilT 20%nat [true; false; true; true] [RVal (ELit 0); RVal (EVar 35%nat)] (@nil (Z * expr)) (@nil (nat * Z)) v r (@nil Z) NoVals
          (famA c s)
          (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x5ec))) M s6u_rom) R1 HR1 Hfr Hms.
        50: (symex_auto; try arm_side).
        49: (symex_auto; try arm_side).
        48: (symex_auto; try arm_side).
        47: (symex_auto; try arm_side).
        46: (symex_auto; try arm_side).
        45: (symex_auto; try arm_side).
        44: (symex_auto; try arm_side).
        43: (symex_auto; try arm_side).
        42: (symex_auto; try arm_side).
        41: (symex_auto; try arm_side).
        40: (symex_auto; try arm_side).
        39: (symex_auto; try arm_side).
        38: (symex_auto; try arm_side).
        37: (symex_auto; try arm_side).
        36: (symex_auto; try arm_side).
        35: (symex_auto; try arm_side).
        34: (symex_auto; try arm_side).
        33: (symex_auto; try arm_side).
        32: (symex_auto; try arm_side).
        31: (symex_auto; try arm_side).
        30: (symex_auto; try arm_side).
        29: (symex_auto; try arm_side).
        28: (symex_auto; try arm_side).
        27: (symex_auto; try arm_side).
        26: (symex_auto; try arm_side).
        25: (symex_auto; try arm_side).
        24: (symex_auto; try arm_side).
        23: (symex_auto; try arm_side).
        22: (symex_auto; try arm_side).
        21: (symex_auto; try arm_side).
        20: (symex_auto; try arm_side).
        19: (symex_auto; try arm_side).
        18: (symex_auto; try arm_side).
        17: (symex_auto; try arm_side).
        16: (symex_auto; try arm_side).
        15: (symex_auto; try arm_side).
        14: (symex_auto; try arm_side).
        13: (symex_auto; try arm_side).
        12: (symex_auto; try arm_side).
        11: (symex_auto; try arm_side).
        10: (symex_auto; try arm_side).
        9: (symex_auto; try arm_side).
        8: (symex_auto; try arm_side).
        7: (symex_auto; try arm_side).
        6: (symex_auto; try arm_side).
        5: (symex_auto; try arm_side).
        4: (symex_auto; try arm_side).
        3: (symex_auto; try arm_side).
        2: (symex_auto; try arm_side).
        1: (symex_auto; try arm_side).
        assert (Hh32 : 0 < ir_have r < 2 ^ 32) by (clear - Hh0 Rnx0 Rhv0 Rnh CI0; lia).
        rewrite (pullr_small' c r Hh32 ltac:(clear - Rbits Hb3; lia) Rhold Hby).
        exists R1. split; [by_run Hms|].
        symex_reg HR1 (26%bv : reg) as G25'. symex_reg HR1 (25%bv : reg) as G22'. symex_reg HR1 (23%bv : reg) as G24'. symex_reg HR1 (19%bv : reg) as G18'.
        cbn [famA] in G22'. rewrite bmod_get in G22' by exact Hby.
        rewrite (zalu_sll_small (arr_get (ic_input c) (ir_next r)) (ir_bits r)) in G22';
          [| clear - Hby; lia | clear - Rbits Hb3; lia | clear - Hby Rbits Hb3; pose proof (pull_hold_lt 0 _ _ (conj (Z.le_refl 0) (Z.pow_pos_nonneg 2 (ir_bits r) ltac:(lia) ltac:(lia))) ltac:(lia) Hby); assert (2 ^ (ir_bits r + 8) <= 2 ^ 64) by (apply Z.pow_le_mono_r; lia); lia].
        split.
        { unfold JREG; cbn [w_r ir_have ir_put ir_left ir_hold ir_bits ir_out ir_next].
          split; [lfix_close Hfr HR1|]. regs_via Hfr.
          - rewrite G24'. rewrite szwrap32_small by (clear - Hh32 CI0 Rnh Rnx0; lia). reflexivity.
          - rewrite G22'. f_equal. lia.
          - rewrite G18'. rewrite lor8_small by (clear - Rbits Hb3; lia). reflexivity.
          - rewrite G25'. f_equal. lia. }
        cbn [w_s w_c w_r ir_have ir_put ir_left ir_hold ir_bits ir_out ir_next ir_in ir_ret].
        split; [clear - Rbits Hb3; lia|].
        split.
        { pose proof (pull_hold_lt _ _ _ Rhold ltac:(clear - Rbits; lia) Hby) as HH.
          unfold RINV; cbn [ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret].
          clear - HH Hh32 Rnx0 Rhv0 Rnh Rpt0 Rlf0 Rpl Rin Rout Routp Rbits Hb3. repeat (split; [lia|]). exact (proj2 HH). }
        repeat (split; [reflexivity|]). reflexivity.
    - (* [comment removed for export] *)
      arm_symex ilT 8%nat [true; true] [RVal (ELit 0)] (@nil (Z * expr)) (@nil (nat * Z)) v r (@nil Z) NoVals F0
        (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x5ec))) M s6u_rom) R1 HR1 Hfr Hms.
      all: try arm_side.
      exists R1. split; [by_run Hms|].
      split.
      { unfold JREG; cbn [w_r]. split; [lfix_close Hfr HR1|]. regs_via Hfr. }
      cbn [w_s w_c w_r]. split; [exact Hb3|]. split; [exact RI|]. repeat (split; [reflexivity|]). reflexivity.
  Qed.

  (* [comment removed for export] *)
  (** typedo_B_f6U: a part of typedo_B_t1U's proof below (its t = 1 branch, then the cv_flush v = Z_TREES branch;
      typedo_B_t1U calls it there) as a named Section lemma (      Qed in the gate): the hypotheses the part uses, in
      context order, with their context names, let-bound names as let binders.
      Generated by                                       (            's                  , lets kept) from a Show dump. *)
  Lemma typedo_B_f6U :
    forall (v : icv)
      (s : inflate_state)
      (c : icall)
      (r1 : iregs)
      (R1 : bvmap 5 word)
      (M : word -> option byte)
      (C : ictx v)
      (HM : LMEM v {| w_s := s; w_c := c; w_r := r1 |} M)
      (HRC : RETC v {| w_s := s; w_c := c; w_r := r1 |} M)
      (HX : LX v {| w_s := s; w_c := c; w_r := r1 |})
      (HF : LFIX v R1)
      (G24 : getr R1 23 = zw (ir_have (w_r {| w_s := s; w_c := c; w_r := r1 |})))
      (G9 : getr R1 9 = zw (cv_P0 v + ir_put (w_r {| w_s := s; w_c := c; w_r := r1 |})))
      (G22 : getr R1 25 = zw (ir_hold (w_r {| w_s := s; w_c := c; w_r := r1 |})))
      (G18 : getr R1 19 = zw (ir_bits (w_r {| w_s := s; w_c := c; w_r := r1 |})))
      (G25 : getr R1 26 = zw (cv_I0 v + ir_next (w_r {| w_s := s; w_c := c; w_r := r1 |})))
      (RI : RINV (cv_NI v) (cv_NO v) r1)
      (CI : CINV (cv_NI v) (cv_NO v) c)
      (Hmode : is_mode s = TYPE \/ is_mode s = TYPEDO)
      (Hb3 : 3 <= ir_bits r1)
      (Cret : ret_ok (getr (cv_R0 v) 1))
      (Csp : 458752 + 256 + 208 <= cv_sp v /\ cv_sp v < 2 ^ 63 /\ cv_sp v mod 16 = 0)
      (CZP : 0 < cv_ZP v /\ cv_ZP v + 112 < 2 ^ 63 /\ cv_ZP v mod 8 = 0)
      (CS : 0 < cv_S v /\ cv_S v + 7176 < 2 ^ 63 /\ cv_S v mod 16 = 0)
      (CI0 : 0 < cv_I0 v /\ cv_I0 v + cv_NI v < 2 ^ 63 /\ 4 <= cv_NI v < 2 ^ 31)
      (CP0 : 0 < cv_P0 v /\ cv_P0 v + cv_NO v < 2 ^ 63 /\ 0 <= cv_NO v < 2 ^ 31)
      (CWB : 0 <= cv_WB v /\ cv_WB v + cv_WN v < 2 ^ 63 /\ (cv_WN v = 0 /\ cv_WB v = 0 \/ 0 < cv_WN v <= 2 ^ 23 /\ 0 < cv_WB v /\ cv_WB v mod 16 = 0))
      (Cflush : 0 <= cv_flush v <= 6)
      (CTOT0 : 0 <= cv_TOT0 v < 2 ^ 64)
      (Chooks : 0 <= cv_fa v < 2 ^ 64 /\ 0 <= cv_ff v < 2 ^ 64 /\ 0 <= cv_opq v < 2 ^ 64)
      (Cnofast : True)
      (CoZ : offimg (cv_ZP v) 112)
      (CoS : offimg (cv_S v) 7176)
      (CoI : 0 < cv_NI v -> offimg (cv_I0 v) (cv_NI v))
      (CoP : 0 < cv_NO v -> offimg (cv_P0 v) (cv_NO v))
      (CoW : offimg (cv_WB v) (cv_WN v))
      (CfZ : sep (cv_sp v - 256 - 208) (256 + 208) (cv_ZP v) 112)
      (CfS : sep (cv_sp v - 256 - 208) (256 + 208) (cv_S v) 7176)
      (CfI : 0 < cv_NI v -> sep (cv_sp v - 256 - 208) (256 + 208) (cv_I0 v) (cv_NI v))
      (CfP : 0 < cv_NO v -> sep (cv_sp v - 256 - 208) (256 + 208) (cv_P0 v) (cv_NO v))
      (CfW : sep (cv_sp v - 256 - 208) (256 + 208) (cv_WB v) (cv_WN v))
      (CZS : sep (cv_ZP v) 112 (cv_S v) 7176)
      (CZI : sep (cv_ZP v) 112 (cv_I0 v) (cv_NI v))
      (CZO : sep (cv_ZP v) 112 (cv_P0 v) (cv_NO v))
      (CZW : sep (cv_ZP v) 112 (cv_WB v) (cv_WN v))
      (CSI : 0 < cv_NI v -> sep (cv_S v) 7176 (cv_I0 v) (cv_NI v))
      (CSP : 0 < cv_NO v -> sep (cv_S v) 7176 (cv_P0 v) (cv_NO v))
      (CSW : sep (cv_S v) 7176 (cv_WB v) (cv_WN v))
      (CIP : sep (cv_I0 v) (cv_NI v) (cv_P0 v) (cv_NO v))
      (CIW : 0 < cv_NI v -> sep (cv_I0 v) (cv_NI v) (cv_WB v) (cv_WN v))
      (CPW : 0 < cv_NO v -> sep (cv_P0 v) (cv_NO v) (cv_WB v) (cv_WN v))
      (Csp47 : cv_sp v <= 2 ^ 47)
      (CSb : cv_S v + 7176 <= cv_sp v - 256 - 208)
      (Mrod : rod6_clear M)
      (Msc : is6_scalars M (cv_S v) {| q_strm := cv_ZP v; q_window := cv_WB v |} (iset_head s (cv_hd v)))
      (Mlens : cells s6u_segs M (cv_S v + 168) 2 2 320 (arr_get (is_lens s)))
      (Mwork : cells s6u_segs M (cv_S v + 808) 2 2 288 (arr_get (is_work s)))
      (Mcodes : cells s6u_segs M (cv_S v + 1384) 4 4 1444 (arr_get (is_codes s)))
      (Mwin : cv_WN v <> 0 -> cells s6u_segs M (cv_WB v) 1 1 (cv_WN v) (arr_get (is_window s)))
      (Minp : cells s6u_segs M (cv_I0 v) 1 1 (cv_NI v) (arr_get (ic_input c)))
      (Mout : cells s6u_segs M (cv_P0 v) 1 1 (ir_put r1) (arr_get (ic_outbuf c)))
      (Mzs : izs6 v M c)
      (Mfr : iframe6 v M)
      (Moutc : cell s6u_segs M (cv_sp v - 256 + 88) 8 (ir_out r1))
      (Mleftc : cell s6u_segs M (cv_sp v - 256 + 112) 8 (ir_left r1))
      (Mmap_f : forall x : word, cv_sp v - 256 - 208 <= bv_unsigned x < cv_sp v - 256 - 208 + (256 + 208) -> M x <> None)
      (Mmap_Z : forall x : word, cv_ZP v <= bv_unsigned x < cv_ZP v + 112 -> M x <> None)
      (Mmap_S : forall x : word, cv_S v <= bv_unsigned x < cv_S v + 7176 -> M x <> None)
      (Mmap_P : forall x : word, cv_P0 v <= bv_unsigned x < cv_P0 v + cv_NO v -> M x <> None)
      (Mmap_W : cv_WN v <> 0 -> forall x : word, cv_WB v <= bv_unsigned x < cv_WB v + cv_WN v -> M x <> None)
      (Fsv : forall r o : Z, In (r, o) saved_slots -> cell s6u_segs M (cv_sp v - 256 + o) 8 (bv_unsigned (getr (cv_R0 v) (Z_to_bv 5 r))))
      (Fflush : cell s6u_segs M (cv_sp v - 256 + 136) 8 (cv_flush v))
      (Flens : cell s6u_segs M (cv_sp v - 256 + 128) 8 (cv_S v + 168))
      (Fnlens : cell s6u_segs M (cv_sp v - 256 + 120) 8 (- (cv_S v + 169)))
      (Fm16224 : cell s6u_segs M (cv_sp v - 256 + 104) 8 (-16180))
      (Fjtab : cell s6u_segs M (cv_sp v - 256 + 96) 8 AddrU.a_inflate_1)
      (Fbad : cell s6u_segs M (cv_sp v - 256 + 80) 8 16209)
      (Fin : cell s6u_segs M (cv_sp v - 256 + 72) 8 (cv_NI v - 4))
      (Fsane : cell s6u_segs M (cv_sp v - 256 + 56) 8 (cv_S v + 7160))
      (Ffl5 : cell s6u_segs M (cv_sp v - 256 + 48) 8 (cv_flush v - 5))
      (Fnext : cell s6u_segs M (cv_sp v - 256 + 40) 8 (cv_S v + 160))
      (Fwork : cell s6u_segs M (cv_sp v - 256 + 32) 8 (cv_S v + 808))
      (Fcodes : cell s6u_segs M (cv_sp v - 256 + 24) 8 (cv_S v + 1384))
      (Flenb : cell s6u_segs M (cv_sp v - 256 + 16) 8 (cv_S v + 136))
      (Fdistb : cell s6u_segs M (cv_sp v - 256 + 8) 8 (cv_S v + 140))
      (Mret : cell s6u_segs M (cv_sp v - 256 + 64) 8 (ir_ret r1))
      (Xwrap : id (((is_wrap s = 5 \/ is_wrap s = 1) \/ is_wrap s = 0 /\ 8 <= is_wbits s) \/ is_wrap s = 2 \/ is_wrap s = 3 \/ is_wrap s = 6 \/ is_wrap s = 7))
      (Xwbits : id ((is_wbits s = 0 /\ (is_mode s = HEAD \/ is_mode s = BAD) \/ 8 <= is_wbits s <= 23) /\ (cv_WN v = 0 \/ 1 <= is_wbits s /\ cv_WN v = 2 ^ is_wbits s)))
      (Xlive : live_mode (is_mode s))
      (Xflags : id (is_flags s = 0 \/ is_flags s = -1 /\ (is_mode s = HEAD \/ is_mode s = BAD) /\ ir_out r1 = ir_left r1 \/ is_flags s = -1 /\ is_wrap s = 0 \/ (is_wrap s = 2 \/ is_wrap s = 3 \/ is_wrap s = 6 \/ is_wrap s = 7) /\ - 2 ^ 31 <= is_flags s < 2 ^ 31))
      (Xin : ir_in r1 = cv_NI v)
      (Xret : - 2 ^ 31 <= ir_ret r1 < 2 ^ 31)
      (Xmsg : -1 <= ic_msg c <= 27)
      (Xhd : is_havedict s = 0 \/ is_havedict s = 1)
      (Xbk : bk_ok (is_mode s) (is_back s))
      (Xfg : id (is_mode s = FLAGS -> is_wrap s = 2 \/ is_wrap s = 3 \/ is_wrap s = 6 \/ is_wrap s = 7))
      (Xwrap_rng : 0 <= is_wrap s <= 7)
      (Xwbits_rng : 0 <= is_wbits s <= 23)
      (G2 : getr R1 2 = zw (cv_sp v - 256))
      (G27 : getr R1 8 = zw (cv_S v))
      (G13 : getr R1 13 = zw (cv_ZP v))
      (G8 : getr R1 18 = zw (cv_ZP v))
      (G11 : getr R1 11 = zw (cv_flush v))
      (G1 : getr R1 1 = zw 16209)
      (G3 : getr R1 3 = getr (cv_R0 v) 3)
      (G4 : getr R1 4 = getr (cv_R0 v) 4)
      (Rnx0 : 0 <= ir_next r1)
      (Rhv0 : 0 <= ir_have r1)
      (Rnh : ir_next r1 + ir_have r1 = cv_NI v)
      (Rpt0 : 0 <= ir_put r1)
      (Rlf0 : 0 <= ir_left r1)
      (Rpl : ir_put r1 + ir_left r1 = cv_NO v)
      (Rin : ir_in r1 = cv_NI v)
      (Rout : ir_left r1 <= ir_out r1 <= cv_NO v)
      (Routp : ir_out r1 - ir_left r1 <= ir_put r1)
      (Rbits : 0 <= ir_bits r1 < 64)
      (Rhold : 0 <= ir_hold r1 < 2 ^ ir_bits r1)
      (Rhold64 : 0 <= ir_hold r1 < 2 ^ 64)
      (Cil : arr_len (ic_input c) = cv_NI v)
      (Col : arr_len (ic_outbuf c) = cv_NO v)
      (Cni0 : 0 <= ic_next_in c)
      (Cai0 : 0 <= ic_avail_in c)
      (Cnai : ic_next_in c + ic_avail_in c = cv_NI v)
      (Cno0 : 0 <= ic_next_out c)
      (Cao0 : 0 <= ic_avail_out c)
      (Cnao : ic_next_out c + ic_avail_out c = cv_NO v)
      (Cinb : forall i : Z, 0 <= i < cv_NI v -> 0 <= arr_get (ic_input c) i < 256)
      (Coutb : forall i : Z, 0 <= i < cv_NO v -> 0 <= arr_get (ic_outbuf c) i < 256)
      (Cti : 0 <= ic_total_in c < 2 ^ 64)
      (Cto : 0 <= ic_total_out c < 2 ^ 64)
      (Cad : 0 <= ic_adler c < 2 ^ 64)
      (Cdt : - 2 ^ 31 <= ic_data_type c < 2 ^ 31)
      (Hh1 : 0 <= ir_hold r1 < 2 ^ ir_bits r1)
      (NH : is_mode s <> HEAD)
      (NB : is_mode s <> BAD),
    let t : Z := (ir_hold r1 / 2 ^ 1) mod 2 ^ 2 in
    let lastv : Z := ir_hold r1 mod 2 ^ 1 in
    forall (Ht : 0 <= t < 4)
      (Hlastv : 0 <= lastv < 2)
      (Et : ir_hold r1 mod 2 ^ 3 / 2 ^ 1 = t)
      (El : ir_hold r1 mod 2 ^ 1 = lastv)
      (Hput : 0 <= ir_put r1 <= cv_NO v),
    let r' : iregs := r_drop3 r1 in
    forall (HM0 : LMEM v {| w_s := s; w_c := c; w_r := r' |} M),
    let s1 : inflate_state := iset_last s lastv in
    let M1 : word -> option byte := wbytes M (zw (cv_S v + 12)) (Z_to_le_bytes 4 lastv) in
    forall (HM1 : LMEM v {| w_s := s1; w_c := c; w_r := r' |} M1)
      (T2 : t <> 2)
      (T0 : t <> 0)
      (T1 : t = 1)
      (CS8 : cv_S v mod 8 = 0)
      (HS7 : Z.land (cv_S v) 7 = 0)
      (F6 : cv_flush v = Z_TREES),
    exists (R' : bvmap 5 word) (M' : word -> option byte) (pc' : Z), msteps s6u_segs (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x64c))) M s6u_rom) (mkst R' (Z_to_bv 64 pc') M' s6u_rom) /\ arm_post v {| w_s := s; w_c := c; w_r := r1 |} M (ALeave {| w_s := iset_mode (fixedtables s1) LEN_; w_c := c; w_r := r' |}) R' M' pc'.
  Proof.
    intros v s c r1 R1 M C HM HRC HX HF G24 G9 G22 G18 G25 RI CI Hmode Hb3 Cret Csp CZP CS CI0 CP0 CWB Cflush CTOT0 Chooks Cnofast CoZ CoS CoI CoP CoW CfZ CfS CfI CfP CfW CZS CZI CZO CZW CSI CSP CSW CIP CIW CPW Csp47 CSb Mrod Msc Mlens Mwork Mcodes Mwin Minp Mout Mzs Mfr Moutc Mleftc Mmap_f Mmap_Z Mmap_S Mmap_P Mmap_W Fsv Fflush Flens Fnlens Fm16224 Fjtab Fbad Fin Fsane Ffl5 Fnext Fwork Fcodes Flenb Fdistb Mret Xwrap Xwbits Xlive Xflags Xin Xret Xmsg Xhd Xbk Xfg Xwrap_rng Xwbits_rng G2 G27 G13 G8 G11 G1 G3 G4 Rnx0 Rhv0 Rnh Rpt0 Rlf0 Rpl Rin Rout Routp Rbits Rhold Rhold64 Cil Col Cni0 Cai0 Cnai Cno0 Cao0 Cnao Cinb Coutb Cti Cto Cad Cdt Hh1 NH NB t lastv Ht Hlastv Et El Hput r' HM0 s1 M1 HM1 T2 T0 T1 CS8 HS7 F6.
        arm_symexS ilS 60%nat [false; true; false; false; false] [RVal (ELit 16209); RVal (EVar 35%nat); RVal (EVar 45%nat)] (@nil (Z * expr)) [(45%nat, 2 ^ 64)] v r1 [ir_ret r1 mod 2 ^ 64] NoVals (famA c s)
          (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x64c))) M s6u_rom) R' HR' Hfr Hms.
        55: (symex_auto; try arm_side).
        54: (symex_auto; try arm_side).
        53: (symex_auto; try arm_side).
        52: (symex_auto; try arm_side).
        51: (symex_auto; try arm_side).
        50: (symex_auto; try arm_side).
        49: (symex_auto; try arm_side).
        48: (symex_auto; try arm_side).
        47: (symex_auto; try arm_side).
        46: (symex_auto; try arm_side).
        45: (symex_auto; try arm_side).
        44: (symex_auto; try arm_side).
        43: (symex_auto; try arm_side).
        42: (symex_auto; try arm_side).
        41: (symex_auto; try arm_side).
        40: (symex_auto; try arm_side).
        39: (symex_auto; try arm_side).
        38: (symex_auto; try arm_side).
        37: (symex_auto; try arm_side).
        36: (symex_auto; try arm_side).
        35: (symex_auto; try arm_side).
        34: (symex_auto; try arm_side).
        33: (symex_auto; try arm_side).
        32: (symex_auto; try arm_side).
        31: (symex_auto; try arm_side).
        30: (symex_auto; try arm_side).
        29: (symex_auto; try arm_side).
        28: (symex_auto; try arm_side).
        27: (symex_auto; try arm_side).
        26: (symex_auto; try arm_side).
        25: (symex_auto; try arm_side).
        24: (symex_auto; try arm_side).
        23: (symex_auto; try arm_side).
        22: (symex_auto; try arm_side).
        21: (symex_auto; try arm_side).
        20: (symex_auto; try arm_side).
        19: (symex_auto; try arm_side).
        18: (symex_auto; try arm_side).
        17: (symex_auto; try arm_side).
        16: (symex_auto; try arm_side).
        15: (symex_auto; try arm_side).
        14: (symex_auto; try arm_side).
        13: (symex_auto; try arm_side).
        12: (symex_auto; try arm_side).
        11: (symex_auto; try arm_side).
        10: (symex_auto; try arm_side).
        9: (symex_auto; try arm_side).
        8: (symex_auto; try arm_side).
        7: (symex_auto; try arm_side).
        6: (symex_auto; try arm_side).
        5: (symex_auto; try arm_side).
        4: (symex_auto; try arm_side).
        3: (symex_auto; try arm_side).
        2: (symex_auto; try arm_side).
        1: (symex_auto; try arm_side).
        all: try (rewrite HS7; reflexivity).
        all: match goal with |- exists _ _ _, _ => idtac | |- ?G => idtac "FIXED TREES LEFT" G end.
        set (M2 := wbytes M1 (zw (cv_S v + 120)) (Z_to_le_bytes 8 AddrU.d_inflate__fixedtables__lenfix)).
        set (M3 := wbytes M2 (zw (cv_S v + 128)) (Z_to_le_bytes 8 AddrU.d_inflate__fixedtables__distfix)).
        set (M4 := wbytes M3 (zw (cv_S v + 136)) (Z_to_le_bytes 8 21474836489)).
        set (M5 := wbytes M4 (zw (cv_S v + 8)) (Z_to_le_bytes 4 16199)).
        assert (HM2 : LMEM v (mkW (iset_lencode s1 CLenfix) c r') M2).
        { apply (LMEM_store_scalar v C _ c r' _ M1 120 _ HM1); [clear; lia | cbn; clear; lia | exact Hput | | st_eq | st_eq | st_eq | st_eq].
          apply (is6_upd_lencode_h M1 (cv_S v) _ _ CLenfix (lm_sc _ _ _ HM1)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
        assert (HM3 : LMEM v (mkW (iset_distcode (iset_lencode s1 CLenfix) CDistfix) c r') M3).
        { apply (LMEM_store_scalar v C _ c r' _ M2 128 _ HM2); [clear; lia | cbn; clear; lia | exact Hput | | st_eq | st_eq | st_eq | st_eq].
          apply (is6_upd_distcode_h M2 (cv_S v) _ _ CDistfix (lm_sc _ _ _ HM2)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
        assert (HM4 : LMEM v (mkW (iset_distbits (iset_lenbits (iset_distcode (iset_lencode s1 CLenfix) CDistfix) 9) 5) c r') M4).
        { apply (LMEM_store_scalar v C _ c r' _ M3 136 _ HM3); [clear; lia | cbn; clear; lia | exact Hput | | st_eq | st_eq | st_eq | st_eq].
          subst M4. rewrite (wbytes_sd_split M3 (cv_S v + 136) 21474836489).
          replace (cv_S v + 136 + 4) with (cv_S v + 140) by lia. change (Z.shiftr 21474836489 32) with 5.
          apply (is6_upd_distbits_h _ (cv_S v) _ _ 5); [| clear - CS; lia | clear - CS; unfold is6_SIZE; lia].
          rewrite (le4_eqm 21474836489 9) by reflexivity.
          apply (is6_upd_lenbits_h M3 (cv_S v) _ _ 9 (lm_sc _ _ _ HM3)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
        assert (Efx : iset_distbits (iset_lenbits (iset_distcode (iset_lencode s1 CLenfix) CDistfix) 9) 5 = fixedtables s1) by (clear; unfold fixedtables; destruct s1; reflexivity).
        rewrite Efx in HM4.
        assert (HM5 : LMEM v (mkW (iset_mode (fixedtables s1) LEN_) c r') M5).
        { apply (LMEM_store_scalar v C _ c r' _ M4 8 _ HM4); [clear; lia | cbn; clear; lia | exact Hput | | st_eq | st_eq | st_eq | st_eq].
          apply (is6_upd_mode_h M4 (cv_S v) _ _ LEN_ (lm_sc _ _ _ HM4)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
        exists R', M5, pc6_leave. split; [subst M5 M4 M3 M2 M1; rewrite El in Hms; by_run Hms|].
        cbn [arm_post]. split; [reflexivity|]. split.
        2:{ subst M5 M4 M3 M2 M1.
            do 5 (apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1)); [| lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia]).
            apply MFRAME_refl. }
        split; [exact HM5|]. split.
        { apply (LX_step0 v s c r1 _ c r' HX NH NB); subst s1 r'; try reflexivity; try (clear; unfold fixedtables; destruct s; reflexivity);
          [live_mode_tac | exact Xret | exact Xmsg
          | (* B6 (C): bk_ok at the literal mode LEN_ closed from the mode alone (one local one-step equation and a
               rewrite), in place of bk_side, whose cbn left the kernel a conversion between two projections of the
               six-setter state (a proof-only change) *)
            assert (Mm : forall x m, is_mode (iset_mode x m) = m) by reflexivity;
            unfold bk_ok; rewrite Mm; split; intros E; exfalso; clear - E; cbv [LEN_ LENEXT DIST] in E; lia]. }
        split; [subst s1; clear; split; [| split]; unfold fixedtables; destruct s; reflexivity|].
        symex_reg HR' (25%bv : reg) as G22'. symex_reg HR' (19%bv : reg) as G18'. symex_reg HR' (27%bv : reg) as G26'.
        unfold LREG_leave, LVARS, INF_FRAME; cbn [w_r]. subst r'. cbn [r_drop3 ir_have ir_put ir_left ir_hold ir_bits ir_out ir_next ir_ret irset_bits irset_hold].
        repeat match goal with |- _ /\ _ => split end;
          first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end
                | exact G22'
                | rewrite G18'; first [reflexivity | rewrite szwrap32_small by (clear - Hb3 Rbits; lia); reflexivity | f_equal; lia]
                | rewrite G26'; apply zw_neg_mod
                | match goal with |- ?G => idtac "FIXED TREES REG LEFT" G end ].
  Qed.

  (** typedo_B_nf6U: a part of typedo_B_t1U's proof below (its t = 1 branch, then the cv_flush v <> Z_TREES branch;
      typedo_B_t1U calls it there) as a named Section lemma (      Qed in the gate): the hypotheses the part uses,
      in context order, with their context names, let-bound names as let binders.
      Generated by                                       (            's                  , lets kept) from a Show dump. *)
  Lemma typedo_B_nf6U :
    forall (v : icv)
      (s : inflate_state)
      (c : icall)
      (r1 : iregs)
      (R1 : bvmap 5 word)
      (M : word -> option byte)
      (C : ictx v)
      (HM : LMEM v {| w_s := s; w_c := c; w_r := r1 |} M)
      (HRC : RETC v {| w_s := s; w_c := c; w_r := r1 |} M)
      (HX : LX v {| w_s := s; w_c := c; w_r := r1 |})
      (HF : LFIX v R1)
      (G24 : getr R1 23 = zw (ir_have (w_r {| w_s := s; w_c := c; w_r := r1 |})))
      (G9 : getr R1 9 = zw (cv_P0 v + ir_put (w_r {| w_s := s; w_c := c; w_r := r1 |})))
      (G22 : getr R1 25 = zw (ir_hold (w_r {| w_s := s; w_c := c; w_r := r1 |})))
      (G18 : getr R1 19 = zw (ir_bits (w_r {| w_s := s; w_c := c; w_r := r1 |})))
      (G25 : getr R1 26 = zw (cv_I0 v + ir_next (w_r {| w_s := s; w_c := c; w_r := r1 |})))
      (RI : RINV (cv_NI v) (cv_NO v) r1)
      (CI : CINV (cv_NI v) (cv_NO v) c)
      (Hmode : is_mode s = TYPE \/ is_mode s = TYPEDO)
      (Hb3 : 3 <= ir_bits r1)
      (Cret : ret_ok (getr (cv_R0 v) 1))
      (Csp : 458752 + 256 + 208 <= cv_sp v /\ cv_sp v < 2 ^ 63 /\ cv_sp v mod 16 = 0)
      (CZP : 0 < cv_ZP v /\ cv_ZP v + 112 < 2 ^ 63 /\ cv_ZP v mod 8 = 0)
      (CS : 0 < cv_S v /\ cv_S v + 7176 < 2 ^ 63 /\ cv_S v mod 16 = 0)
      (CI0 : 0 < cv_I0 v /\ cv_I0 v + cv_NI v < 2 ^ 63 /\ 4 <= cv_NI v < 2 ^ 31)
      (CP0 : 0 < cv_P0 v /\ cv_P0 v + cv_NO v < 2 ^ 63 /\ 0 <= cv_NO v < 2 ^ 31)
      (CWB : 0 <= cv_WB v /\ cv_WB v + cv_WN v < 2 ^ 63 /\ (cv_WN v = 0 /\ cv_WB v = 0 \/ 0 < cv_WN v <= 2 ^ 23 /\ 0 < cv_WB v /\ cv_WB v mod 16 = 0))
      (Cflush : 0 <= cv_flush v <= 6)
      (CTOT0 : 0 <= cv_TOT0 v < 2 ^ 64)
      (Chooks : 0 <= cv_fa v < 2 ^ 64 /\ 0 <= cv_ff v < 2 ^ 64 /\ 0 <= cv_opq v < 2 ^ 64)
      (Cnofast : True)
      (CoZ : offimg (cv_ZP v) 112)
      (CoS : offimg (cv_S v) 7176)
      (CoI : 0 < cv_NI v -> offimg (cv_I0 v) (cv_NI v))
      (CoP : 0 < cv_NO v -> offimg (cv_P0 v) (cv_NO v))
      (CoW : offimg (cv_WB v) (cv_WN v))
      (CfZ : sep (cv_sp v - 256 - 208) (256 + 208) (cv_ZP v) 112)
      (CfS : sep (cv_sp v - 256 - 208) (256 + 208) (cv_S v) 7176)
      (CfI : 0 < cv_NI v -> sep (cv_sp v - 256 - 208) (256 + 208) (cv_I0 v) (cv_NI v))
      (CfP : 0 < cv_NO v -> sep (cv_sp v - 256 - 208) (256 + 208) (cv_P0 v) (cv_NO v))
      (CfW : sep (cv_sp v - 256 - 208) (256 + 208) (cv_WB v) (cv_WN v))
      (CZS : sep (cv_ZP v) 112 (cv_S v) 7176)
      (CZI : sep (cv_ZP v) 112 (cv_I0 v) (cv_NI v))
      (CZO : sep (cv_ZP v) 112 (cv_P0 v) (cv_NO v))
      (CZW : sep (cv_ZP v) 112 (cv_WB v) (cv_WN v))
      (CSI : 0 < cv_NI v -> sep (cv_S v) 7176 (cv_I0 v) (cv_NI v))
      (CSP : 0 < cv_NO v -> sep (cv_S v) 7176 (cv_P0 v) (cv_NO v))
      (CSW : sep (cv_S v) 7176 (cv_WB v) (cv_WN v))
      (CIP : sep (cv_I0 v) (cv_NI v) (cv_P0 v) (cv_NO v))
      (CIW : 0 < cv_NI v -> sep (cv_I0 v) (cv_NI v) (cv_WB v) (cv_WN v))
      (CPW : 0 < cv_NO v -> sep (cv_P0 v) (cv_NO v) (cv_WB v) (cv_WN v))
      (Csp47 : cv_sp v <= 2 ^ 47)
      (CSb : cv_S v + 7176 <= cv_sp v - 256 - 208)
      (Mrod : rod6_clear M)
      (Msc : is6_scalars M (cv_S v) {| q_strm := cv_ZP v; q_window := cv_WB v |} (iset_head s (cv_hd v)))
      (Mlens : cells s6u_segs M (cv_S v + 168) 2 2 320 (arr_get (is_lens s)))
      (Mwork : cells s6u_segs M (cv_S v + 808) 2 2 288 (arr_get (is_work s)))
      (Mcodes : cells s6u_segs M (cv_S v + 1384) 4 4 1444 (arr_get (is_codes s)))
      (Mwin : cv_WN v <> 0 -> cells s6u_segs M (cv_WB v) 1 1 (cv_WN v) (arr_get (is_window s)))
      (Minp : cells s6u_segs M (cv_I0 v) 1 1 (cv_NI v) (arr_get (ic_input c)))
      (Mout : cells s6u_segs M (cv_P0 v) 1 1 (ir_put r1) (arr_get (ic_outbuf c)))
      (Mzs : izs6 v M c)
      (Mfr : iframe6 v M)
      (Moutc : cell s6u_segs M (cv_sp v - 256 + 88) 8 (ir_out r1))
      (Mleftc : cell s6u_segs M (cv_sp v - 256 + 112) 8 (ir_left r1))
      (Mmap_f : forall x : word, cv_sp v - 256 - 208 <= bv_unsigned x < cv_sp v - 256 - 208 + (256 + 208) -> M x <> None)
      (Mmap_Z : forall x : word, cv_ZP v <= bv_unsigned x < cv_ZP v + 112 -> M x <> None)
      (Mmap_S : forall x : word, cv_S v <= bv_unsigned x < cv_S v + 7176 -> M x <> None)
      (Mmap_P : forall x : word, cv_P0 v <= bv_unsigned x < cv_P0 v + cv_NO v -> M x <> None)
      (Mmap_W : cv_WN v <> 0 -> forall x : word, cv_WB v <= bv_unsigned x < cv_WB v + cv_WN v -> M x <> None)
      (Fsv : forall r o : Z, In (r, o) saved_slots -> cell s6u_segs M (cv_sp v - 256 + o) 8 (bv_unsigned (getr (cv_R0 v) (Z_to_bv 5 r))))
      (Fflush : cell s6u_segs M (cv_sp v - 256 + 136) 8 (cv_flush v))
      (Flens : cell s6u_segs M (cv_sp v - 256 + 128) 8 (cv_S v + 168))
      (Fnlens : cell s6u_segs M (cv_sp v - 256 + 120) 8 (- (cv_S v + 169)))
      (Fm16224 : cell s6u_segs M (cv_sp v - 256 + 104) 8 (-16180))
      (Fjtab : cell s6u_segs M (cv_sp v - 256 + 96) 8 AddrU.a_inflate_1)
      (Fbad : cell s6u_segs M (cv_sp v - 256 + 80) 8 16209)
      (Fin : cell s6u_segs M (cv_sp v - 256 + 72) 8 (cv_NI v - 4))
      (Fsane : cell s6u_segs M (cv_sp v - 256 + 56) 8 (cv_S v + 7160))
      (Ffl5 : cell s6u_segs M (cv_sp v - 256 + 48) 8 (cv_flush v - 5))
      (Fnext : cell s6u_segs M (cv_sp v - 256 + 40) 8 (cv_S v + 160))
      (Fwork : cell s6u_segs M (cv_sp v - 256 + 32) 8 (cv_S v + 808))
      (Fcodes : cell s6u_segs M (cv_sp v - 256 + 24) 8 (cv_S v + 1384))
      (Flenb : cell s6u_segs M (cv_sp v - 256 + 16) 8 (cv_S v + 136))
      (Fdistb : cell s6u_segs M (cv_sp v - 256 + 8) 8 (cv_S v + 140))
      (Mret : cell s6u_segs M (cv_sp v - 256 + 64) 8 (ir_ret r1))
      (Xwrap : id (((is_wrap s = 5 \/ is_wrap s = 1) \/ is_wrap s = 0 /\ 8 <= is_wbits s) \/ is_wrap s = 2 \/ is_wrap s = 3 \/ is_wrap s = 6 \/ is_wrap s = 7))
      (Xwbits : id ((is_wbits s = 0 /\ (is_mode s = HEAD \/ is_mode s = BAD) \/ 8 <= is_wbits s <= 23) /\ (cv_WN v = 0 \/ 1 <= is_wbits s /\ cv_WN v = 2 ^ is_wbits s)))
      (Xlive : live_mode (is_mode s))
      (Xflags : id (is_flags s = 0 \/ is_flags s = -1 /\ (is_mode s = HEAD \/ is_mode s = BAD) /\ ir_out r1 = ir_left r1 \/ is_flags s = -1 /\ is_wrap s = 0 \/ (is_wrap s = 2 \/ is_wrap s = 3 \/ is_wrap s = 6 \/ is_wrap s = 7) /\ - 2 ^ 31 <= is_flags s < 2 ^ 31))
      (Xin : ir_in r1 = cv_NI v)
      (Xret : - 2 ^ 31 <= ir_ret r1 < 2 ^ 31)
      (Xmsg : -1 <= ic_msg c <= 27)
      (Xhd : is_havedict s = 0 \/ is_havedict s = 1)
      (Xbk : bk_ok (is_mode s) (is_back s))
      (Xfg : id (is_mode s = FLAGS -> is_wrap s = 2 \/ is_wrap s = 3 \/ is_wrap s = 6 \/ is_wrap s = 7))
      (Xwrap_rng : 0 <= is_wrap s <= 7)
      (Xwbits_rng : 0 <= is_wbits s <= 23)
      (G2 : getr R1 2 = zw (cv_sp v - 256))
      (G27 : getr R1 8 = zw (cv_S v))
      (G13 : getr R1 13 = zw (cv_ZP v))
      (G8 : getr R1 18 = zw (cv_ZP v))
      (G11 : getr R1 11 = zw (cv_flush v))
      (G1 : getr R1 1 = zw 16209)
      (G3 : getr R1 3 = getr (cv_R0 v) 3)
      (G4 : getr R1 4 = getr (cv_R0 v) 4)
      (Rnx0 : 0 <= ir_next r1)
      (Rhv0 : 0 <= ir_have r1)
      (Rnh : ir_next r1 + ir_have r1 = cv_NI v)
      (Rpt0 : 0 <= ir_put r1)
      (Rlf0 : 0 <= ir_left r1)
      (Rpl : ir_put r1 + ir_left r1 = cv_NO v)
      (Rin : ir_in r1 = cv_NI v)
      (Rout : ir_left r1 <= ir_out r1 <= cv_NO v)
      (Routp : ir_out r1 - ir_left r1 <= ir_put r1)
      (Rbits : 0 <= ir_bits r1 < 64)
      (Rhold : 0 <= ir_hold r1 < 2 ^ ir_bits r1)
      (Rhold64 : 0 <= ir_hold r1 < 2 ^ 64)
      (Cil : arr_len (ic_input c) = cv_NI v)
      (Col : arr_len (ic_outbuf c) = cv_NO v)
      (Cni0 : 0 <= ic_next_in c)
      (Cai0 : 0 <= ic_avail_in c)
      (Cnai : ic_next_in c + ic_avail_in c = cv_NI v)
      (Cno0 : 0 <= ic_next_out c)
      (Cao0 : 0 <= ic_avail_out c)
      (Cnao : ic_next_out c + ic_avail_out c = cv_NO v)
      (Cinb : forall i : Z, 0 <= i < cv_NI v -> 0 <= arr_get (ic_input c) i < 256)
      (Coutb : forall i : Z, 0 <= i < cv_NO v -> 0 <= arr_get (ic_outbuf c) i < 256)
      (Cti : 0 <= ic_total_in c < 2 ^ 64)
      (Cto : 0 <= ic_total_out c < 2 ^ 64)
      (Cad : 0 <= ic_adler c < 2 ^ 64)
      (Cdt : - 2 ^ 31 <= ic_data_type c < 2 ^ 31)
      (Hh1 : 0 <= ir_hold r1 < 2 ^ ir_bits r1)
      (NH : is_mode s <> HEAD)
      (NB : is_mode s <> BAD),
    let t : Z := (ir_hold r1 / 2 ^ 1) mod 2 ^ 2 in
    let lastv : Z := ir_hold r1 mod 2 ^ 1 in
    forall (Ht : 0 <= t < 4)
      (Hlastv : 0 <= lastv < 2)
      (Et : ir_hold r1 mod 2 ^ 3 / 2 ^ 1 = t)
      (El : ir_hold r1 mod 2 ^ 1 = lastv)
      (Hput : 0 <= ir_put r1 <= cv_NO v),
    let r' : iregs := r_drop3 r1 in
    forall (HM0 : LMEM v {| w_s := s; w_c := c; w_r := r' |} M),
    let s1 : inflate_state := iset_last s lastv in
    let M1 : word -> option byte := wbytes M (zw (cv_S v + 12)) (Z_to_le_bytes 4 lastv) in
    forall (HM1 : LMEM v {| w_s := s1; w_c := c; w_r := r' |} M1)
      (T2 : t <> 2)
      (T0 : t <> 0)
      (T1 : t = 1)
      (CS8 : cv_S v mod 8 = 0)
      (HS7 : Z.land (cv_S v) 7 = 0)
      (F6 : cv_flush v <> Z_TREES),
    exists (R' : bvmap 5 word) (M' : word -> option byte) (pc' : Z), msteps s6u_segs (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x64c))) M s6u_rom) (mkst R' (Z_to_bv 64 pc') M' s6u_rom) /\ arm_post v {| w_s := s; w_c := c; w_r := r1 |} M (ARun () {| w_s := iset_mode (fixedtables s1) LEN_; w_c := c; w_r := r' |}) R' M' pc'.
  Proof.
    intros v s c r1 R1 M C HM HRC HX HF G24 G9 G22 G18 G25 RI CI Hmode Hb3 Cret Csp CZP CS CI0 CP0 CWB Cflush CTOT0 Chooks Cnofast CoZ CoS CoI CoP CoW CfZ CfS CfI CfP CfW CZS CZI CZO CZW CSI CSP CSW CIP CIW CPW Csp47 CSb Mrod Msc Mlens Mwork Mcodes Mwin Minp Mout Mzs Mfr Moutc Mleftc Mmap_f Mmap_Z Mmap_S Mmap_P Mmap_W Fsv Fflush Flens Fnlens Fm16224 Fjtab Fbad Fin Fsane Ffl5 Fnext Fwork Fcodes Flenb Fdistb Mret Xwrap Xwbits Xlive Xflags Xin Xret Xmsg Xhd Xbk Xfg Xwrap_rng Xwbits_rng G2 G27 G13 G8 G11 G1 G3 G4 Rnx0 Rhv0 Rnh Rpt0 Rlf0 Rpl Rin Rout Routp Rbits Rhold Rhold64 Cil Col Cni0 Cai0 Cnai Cno0 Cao0 Cnao Cinb Coutb Cti Cto Cad Cdt Hh1 NH NB t lastv Ht Hlastv Et El Hput r' HM0 s1 M1 HM1 T2 T0 T1 CS8 HS7 F6.
      arm_symexS ilS 40%nat [false; true; false; false; true] [RVal (ELit 16209); RVal (EVar 35%nat)] (@nil (Z * expr)) (@nil (nat * Z)) v r1 (@nil Z) NoVals (famA c s)
        (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x64c))) M s6u_rom) R' HR' Hfr Hms.
      52: (symex_auto; try arm_side).
      51: (symex_auto; try arm_side).
      50: (symex_auto; try arm_side).
      49: (symex_auto; try arm_side).
      48: (symex_auto; try arm_side).
      47: (symex_auto; try arm_side).
      46: (symex_auto; try arm_side).
      45: (symex_auto; try arm_side).
      44: (symex_auto; try arm_side).
      43: (symex_auto; try arm_side).
      42: (symex_auto; try arm_side).
      41: (symex_auto; try arm_side).
      40: (symex_auto; try arm_side).
      39: (symex_auto; try arm_side).
      38: (symex_auto; try arm_side).
      37: (symex_auto; try arm_side).
      36: (symex_auto; try arm_side).
      35: (symex_auto; try arm_side).
      34: (symex_auto; try arm_side).
      33: (symex_auto; try arm_side).
      32: (symex_auto; try arm_side).
      31: (symex_auto; try arm_side).
      30: (symex_auto; try arm_side).
      29: (symex_auto; try arm_side).
      28: (symex_auto; try arm_side).
      27: (symex_auto; try arm_side).
      26: (symex_auto; try arm_side).
      25: (symex_auto; try arm_side).
      24: (symex_auto; try arm_side).
      23: (symex_auto; try arm_side).
      22: (symex_auto; try arm_side).
      21: (symex_auto; try arm_side).
      20: (symex_auto; try arm_side).
      19: (symex_auto; try arm_side).
      18: (symex_auto; try arm_side).
      17: (symex_auto; try arm_side).
      16: (symex_auto; try arm_side).
      15: (symex_auto; try arm_side).
      14: (symex_auto; try arm_side).
      13: (symex_auto; try arm_side).
      12: (symex_auto; try arm_side).
      11: (symex_auto; try arm_side).
      10: (symex_auto; try arm_side).
      9: (symex_auto; try arm_side).
      8: (symex_auto; try arm_side).
      7: (symex_auto; try arm_side).
      6: (symex_auto; try arm_side).
      5: (symex_auto; try arm_side).
      4: (symex_auto; try arm_side).
      3: (symex_auto; try arm_side).
      2: (symex_auto; try arm_side).
      1: (symex_auto; try arm_side).
      all: try (rewrite HS7; reflexivity).
      all: lazymatch goal with |- exists _ _ _, _ => idtac | |- ?G => idtac "LEFTT2" G end.
      set (M2 := wbytes M1 (zw (cv_S v + 120)) (Z_to_le_bytes 8 AddrU.d_inflate__fixedtables__lenfix)).
      set (M3 := wbytes M2 (zw (cv_S v + 128)) (Z_to_le_bytes 8 AddrU.d_inflate__fixedtables__distfix)).
      set (M4 := wbytes M3 (zw (cv_S v + 136)) (Z_to_le_bytes 8 21474836489)).
      set (M5 := wbytes M4 (zw (cv_S v + 8)) (Z_to_le_bytes 4 16199)).
      assert (HM2 : LMEM v (mkW (iset_lencode s1 CLenfix) c r') M2).
      { apply (LMEM_store_scalar v C _ c r' _ M1 120 _ HM1); [clear; lia | cbn; clear; lia | exact Hput | | st_eq | st_eq | st_eq | st_eq].
        apply (is6_upd_lencode_h M1 (cv_S v) _ _ CLenfix (lm_sc _ _ _ HM1)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
      assert (HM3 : LMEM v (mkW (iset_distcode (iset_lencode s1 CLenfix) CDistfix) c r') M3).
      { apply (LMEM_store_scalar v C _ c r' _ M2 128 _ HM2); [clear; lia | cbn; clear; lia | exact Hput | | st_eq | st_eq | st_eq | st_eq].
        apply (is6_upd_distcode_h M2 (cv_S v) _ _ CDistfix (lm_sc _ _ _ HM2)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
      assert (HM4 : LMEM v (mkW (iset_distbits (iset_lenbits (iset_distcode (iset_lencode s1 CLenfix) CDistfix) 9) 5) c r') M4).
      { apply (LMEM_store_scalar v C _ c r' _ M3 136 _ HM3); [clear; lia | cbn; clear; lia | exact Hput | | st_eq | st_eq | st_eq | st_eq].
        subst M4. rewrite (wbytes_sd_split M3 (cv_S v + 136) 21474836489).
        replace (cv_S v + 136 + 4) with (cv_S v + 140) by lia. change (Z.shiftr 21474836489 32) with 5.
        apply (is6_upd_distbits_h _ (cv_S v) _ _ 5); [| clear - CS; lia | clear - CS; unfold is6_SIZE; lia].
        rewrite (le4_eqm 21474836489 9) by reflexivity.
        apply (is6_upd_lenbits_h M3 (cv_S v) _ _ 9 (lm_sc _ _ _ HM3)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
      assert (Efx : iset_distbits (iset_lenbits (iset_distcode (iset_lencode s1 CLenfix) CDistfix) 9) 5 = fixedtables s1) by (clear; unfold fixedtables; destruct s1; reflexivity).
      rewrite Efx in HM4.
      assert (HM5 : LMEM v (mkW (iset_mode (fixedtables s1) LEN_) c r') M5).
      { apply (LMEM_store_scalar v C _ c r' _ M4 8 _ HM4); [clear; lia | cbn; clear; lia | exact Hput | | st_eq | st_eq | st_eq | st_eq].
        apply (is6_upd_mode_h M4 (cv_S v) _ _ LEN_ (lm_sc _ _ _ HM4)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
      arm_disp C HM5 Hfr R2 Hms2 G26' Hfr2.
      exists R2, M5, (arm6_pc (is_mode (iset_mode (fixedtables s1) LEN_))). split; [eapply msteps_trans; [| exact Hms2]; subst M5 M4 M3 M2 M1; rewrite El in Hms; by_run Hms|].
      cbn [arm_post]. split; [reflexivity|]. split; [| split; [subst s1; clear; split; [| split]; unfold fixedtables; destruct s; reflexivity |]].
      - split; [exact HM5|]. split; [subst M5 M4 M3 M2 M1; retc_tower C HRC|]. split.
        + apply (LX_step0 v s c r1 _ c r' HX NH NB); subst s1 r'; try reflexivity; try (clear; unfold fixedtables; destruct s; reflexivity);
          [live_mode_tac | exact Xret | exact Xmsg
          | (* B6 (C): bk_ok at the literal mode LEN_ closed from the mode alone (one local one-step equation and a
               rewrite), in place of bk_side, whose cbn left the kernel a conversion between two projections of the
               six-setter state (a proof-only change) *)
            assert (Mm : forall x m, is_mode (iset_mode x m) = m) by reflexivity;
            unfold bk_ok; rewrite Mm; split; intros E; exfalso; clear - E; cbv [LEN_ LENEXT DIST] in E; lia].
        + symex_reg HR' (25%bv : reg) as G22'. symex_reg HR' (19%bv : reg) as G18'.
          unfold LREG_arm, LVARS; cbn [w_r]. subst r'. cbn [r_drop3 ir_have ir_put ir_left ir_hold ir_bits ir_out ir_next irset_bits irset_hold].
          split; [lfix_close2 Hfr2 Hfr HR'|]. split; [| intros _; exact G26'].
          regs_via2 Hfr2 Hfr.
          * exact G22'.
          * rewrite G18'. rewrite szwrap32_small by (clear - Hb3 Rbits; lia). reflexivity.
      - subst M5 M4 M3 M2 M1.
        do 5 (apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1)); [| lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia]).
        apply MFRAME_refl.
  Qed.

  (** typedo_B_t3U: a tail of typedo_B_t1U's proof below (its t <> 1 branch; typedo_B_t1U calls it there) as a named Section lemma (      Qed in the gate): the hypotheses the tail uses, in
      context order, with their context names, let-bound names as let binders.
      Generated by                                       (            's                  , lets kept) from a Show dump. *)
  Lemma typedo_B_t3U :
    forall (v : icv)
      (s : inflate_state)
      (c : icall)
      (r1 : iregs)
      (R1 : bvmap 5 word)
      (M : word -> option byte)
      (C : ictx v)
      (HM : LMEM v {| w_s := s; w_c := c; w_r := r1 |} M)
      (HRC : RETC v {| w_s := s; w_c := c; w_r := r1 |} M)
      (HX : LX v {| w_s := s; w_c := c; w_r := r1 |})
      (HF : LFIX v R1)
      (G24 : getr R1 23 = zw (ir_have (w_r {| w_s := s; w_c := c; w_r := r1 |})))
      (G9 : getr R1 9 = zw (cv_P0 v + ir_put (w_r {| w_s := s; w_c := c; w_r := r1 |})))
      (G22 : getr R1 25 = zw (ir_hold (w_r {| w_s := s; w_c := c; w_r := r1 |})))
      (G18 : getr R1 19 = zw (ir_bits (w_r {| w_s := s; w_c := c; w_r := r1 |})))
      (G25 : getr R1 26 = zw (cv_I0 v + ir_next (w_r {| w_s := s; w_c := c; w_r := r1 |})))
      (RI : RINV (cv_NI v) (cv_NO v) r1)
      (CI : CINV (cv_NI v) (cv_NO v) c)
      (Hmode : is_mode s = TYPE \/ is_mode s = TYPEDO)
      (Hb3 : 3 <= ir_bits r1)
      (Cret : ret_ok (getr (cv_R0 v) 1))
      (Csp : 458752 + 256 + 208 <= cv_sp v /\ cv_sp v < 2 ^ 63 /\ cv_sp v mod 16 = 0)
      (CZP : 0 < cv_ZP v /\ cv_ZP v + 112 < 2 ^ 63 /\ cv_ZP v mod 8 = 0)
      (CS : 0 < cv_S v /\ cv_S v + 7176 < 2 ^ 63 /\ cv_S v mod 16 = 0)
      (CI0 : 0 < cv_I0 v /\ cv_I0 v + cv_NI v < 2 ^ 63 /\ 4 <= cv_NI v < 2 ^ 31)
      (CP0 : 0 < cv_P0 v /\ cv_P0 v + cv_NO v < 2 ^ 63 /\ 0 <= cv_NO v < 2 ^ 31)
      (CWB : 0 <= cv_WB v /\ cv_WB v + cv_WN v < 2 ^ 63 /\ (cv_WN v = 0 /\ cv_WB v = 0 \/ 0 < cv_WN v <= 2 ^ 23 /\ 0 < cv_WB v /\ cv_WB v mod 16 = 0))
      (Cflush : 0 <= cv_flush v <= 6)
      (CTOT0 : 0 <= cv_TOT0 v < 2 ^ 64)
      (Chooks : 0 <= cv_fa v < 2 ^ 64 /\ 0 <= cv_ff v < 2 ^ 64 /\ 0 <= cv_opq v < 2 ^ 64)
      (Cnofast : True)
      (CoZ : offimg (cv_ZP v) 112)
      (CoS : offimg (cv_S v) 7176)
      (CoI : 0 < cv_NI v -> offimg (cv_I0 v) (cv_NI v))
      (CoP : 0 < cv_NO v -> offimg (cv_P0 v) (cv_NO v))
      (CoW : offimg (cv_WB v) (cv_WN v))
      (CfZ : sep (cv_sp v - 256 - 208) (256 + 208) (cv_ZP v) 112)
      (CfS : sep (cv_sp v - 256 - 208) (256 + 208) (cv_S v) 7176)
      (CfI : 0 < cv_NI v -> sep (cv_sp v - 256 - 208) (256 + 208) (cv_I0 v) (cv_NI v))
      (CfP : 0 < cv_NO v -> sep (cv_sp v - 256 - 208) (256 + 208) (cv_P0 v) (cv_NO v))
      (CfW : sep (cv_sp v - 256 - 208) (256 + 208) (cv_WB v) (cv_WN v))
      (CZS : sep (cv_ZP v) 112 (cv_S v) 7176)
      (CZI : sep (cv_ZP v) 112 (cv_I0 v) (cv_NI v))
      (CZO : sep (cv_ZP v) 112 (cv_P0 v) (cv_NO v))
      (CZW : sep (cv_ZP v) 112 (cv_WB v) (cv_WN v))
      (CSI : 0 < cv_NI v -> sep (cv_S v) 7176 (cv_I0 v) (cv_NI v))
      (CSP : 0 < cv_NO v -> sep (cv_S v) 7176 (cv_P0 v) (cv_NO v))
      (CSW : sep (cv_S v) 7176 (cv_WB v) (cv_WN v))
      (CIP : sep (cv_I0 v) (cv_NI v) (cv_P0 v) (cv_NO v))
      (CIW : 0 < cv_NI v -> sep (cv_I0 v) (cv_NI v) (cv_WB v) (cv_WN v))
      (CPW : 0 < cv_NO v -> sep (cv_P0 v) (cv_NO v) (cv_WB v) (cv_WN v))
      (Csp47 : cv_sp v <= 2 ^ 47)
      (CSb : cv_S v + 7176 <= cv_sp v - 256 - 208)
      (Mrod : rod6_clear M)
      (Msc : is6_scalars M (cv_S v) {| q_strm := cv_ZP v; q_window := cv_WB v |} (iset_head s (cv_hd v)))
      (Mlens : cells s6u_segs M (cv_S v + 168) 2 2 320 (arr_get (is_lens s)))
      (Mwork : cells s6u_segs M (cv_S v + 808) 2 2 288 (arr_get (is_work s)))
      (Mcodes : cells s6u_segs M (cv_S v + 1384) 4 4 1444 (arr_get (is_codes s)))
      (Mwin : cv_WN v <> 0 -> cells s6u_segs M (cv_WB v) 1 1 (cv_WN v) (arr_get (is_window s)))
      (Minp : cells s6u_segs M (cv_I0 v) 1 1 (cv_NI v) (arr_get (ic_input c)))
      (Mout : cells s6u_segs M (cv_P0 v) 1 1 (ir_put r1) (arr_get (ic_outbuf c)))
      (Mzs : izs6 v M c)
      (Mfr : iframe6 v M)
      (Moutc : cell s6u_segs M (cv_sp v - 256 + 88) 8 (ir_out r1))
      (Mleftc : cell s6u_segs M (cv_sp v - 256 + 112) 8 (ir_left r1))
      (Mmap_f : forall x : word, cv_sp v - 256 - 208 <= bv_unsigned x < cv_sp v - 256 - 208 + (256 + 208) -> M x <> None)
      (Mmap_Z : forall x : word, cv_ZP v <= bv_unsigned x < cv_ZP v + 112 -> M x <> None)
      (Mmap_S : forall x : word, cv_S v <= bv_unsigned x < cv_S v + 7176 -> M x <> None)
      (Mmap_P : forall x : word, cv_P0 v <= bv_unsigned x < cv_P0 v + cv_NO v -> M x <> None)
      (Mmap_W : cv_WN v <> 0 -> forall x : word, cv_WB v <= bv_unsigned x < cv_WB v + cv_WN v -> M x <> None)
      (Fsv : forall r o : Z, In (r, o) saved_slots -> cell s6u_segs M (cv_sp v - 256 + o) 8 (bv_unsigned (getr (cv_R0 v) (Z_to_bv 5 r))))
      (Fflush : cell s6u_segs M (cv_sp v - 256 + 136) 8 (cv_flush v))
      (Flens : cell s6u_segs M (cv_sp v - 256 + 128) 8 (cv_S v + 168))
      (Fnlens : cell s6u_segs M (cv_sp v - 256 + 120) 8 (- (cv_S v + 169)))
      (Fm16224 : cell s6u_segs M (cv_sp v - 256 + 104) 8 (-16180))
      (Fjtab : cell s6u_segs M (cv_sp v - 256 + 96) 8 AddrU.a_inflate_1)
      (Fbad : cell s6u_segs M (cv_sp v - 256 + 80) 8 16209)
      (Fin : cell s6u_segs M (cv_sp v - 256 + 72) 8 (cv_NI v - 4))
      (Fsane : cell s6u_segs M (cv_sp v - 256 + 56) 8 (cv_S v + 7160))
      (Ffl5 : cell s6u_segs M (cv_sp v - 256 + 48) 8 (cv_flush v - 5))
      (Fnext : cell s6u_segs M (cv_sp v - 256 + 40) 8 (cv_S v + 160))
      (Fwork : cell s6u_segs M (cv_sp v - 256 + 32) 8 (cv_S v + 808))
      (Fcodes : cell s6u_segs M (cv_sp v - 256 + 24) 8 (cv_S v + 1384))
      (Flenb : cell s6u_segs M (cv_sp v - 256 + 16) 8 (cv_S v + 136))
      (Fdistb : cell s6u_segs M (cv_sp v - 256 + 8) 8 (cv_S v + 140))
      (Mret : cell s6u_segs M (cv_sp v - 256 + 64) 8 (ir_ret r1))
      (Xwrap : id (((is_wrap s = 5 \/ is_wrap s = 1) \/ is_wrap s = 0 /\ 8 <= is_wbits s) \/ is_wrap s = 2 \/ is_wrap s = 3 \/ is_wrap s = 6 \/ is_wrap s = 7))
      (Xwbits : id ((is_wbits s = 0 /\ (is_mode s = HEAD \/ is_mode s = BAD) \/ 8 <= is_wbits s <= 23) /\ (cv_WN v = 0 \/ 1 <= is_wbits s /\ cv_WN v = 2 ^ is_wbits s)))
      (Xlive : live_mode (is_mode s))
      (Xflags : id (is_flags s = 0 \/ is_flags s = -1 /\ (is_mode s = HEAD \/ is_mode s = BAD) /\ ir_out r1 = ir_left r1 \/ is_flags s = -1 /\ is_wrap s = 0 \/ (is_wrap s = 2 \/ is_wrap s = 3 \/ is_wrap s = 6 \/ is_wrap s = 7) /\ - 2 ^ 31 <= is_flags s < 2 ^ 31))
      (Xin : ir_in r1 = cv_NI v)
      (Xret : - 2 ^ 31 <= ir_ret r1 < 2 ^ 31)
      (Xmsg : -1 <= ic_msg c <= 27)
      (Xhd : is_havedict s = 0 \/ is_havedict s = 1)
      (Xbk : bk_ok (is_mode s) (is_back s))
      (Xfg : id (is_mode s = FLAGS -> is_wrap s = 2 \/ is_wrap s = 3 \/ is_wrap s = 6 \/ is_wrap s = 7))
      (Xwrap_rng : 0 <= is_wrap s <= 7)
      (Xwbits_rng : 0 <= is_wbits s <= 23)
      (G2 : getr R1 2 = zw (cv_sp v - 256))
      (G27 : getr R1 8 = zw (cv_S v))
      (G13 : getr R1 13 = zw (cv_ZP v))
      (G8 : getr R1 18 = zw (cv_ZP v))
      (G11 : getr R1 11 = zw (cv_flush v))
      (G1 : getr R1 1 = zw 16209)
      (G3 : getr R1 3 = getr (cv_R0 v) 3)
      (G4 : getr R1 4 = getr (cv_R0 v) 4)
      (Rnx0 : 0 <= ir_next r1)
      (Rhv0 : 0 <= ir_have r1)
      (Rnh : ir_next r1 + ir_have r1 = cv_NI v)
      (Rpt0 : 0 <= ir_put r1)
      (Rlf0 : 0 <= ir_left r1)
      (Rpl : ir_put r1 + ir_left r1 = cv_NO v)
      (Rin : ir_in r1 = cv_NI v)
      (Rout : ir_left r1 <= ir_out r1 <= cv_NO v)
      (Routp : ir_out r1 - ir_left r1 <= ir_put r1)
      (Rbits : 0 <= ir_bits r1 < 64)
      (Rhold : 0 <= ir_hold r1 < 2 ^ ir_bits r1)
      (Rhold64 : 0 <= ir_hold r1 < 2 ^ 64)
      (Cil : arr_len (ic_input c) = cv_NI v)
      (Col : arr_len (ic_outbuf c) = cv_NO v)
      (Cni0 : 0 <= ic_next_in c)
      (Cai0 : 0 <= ic_avail_in c)
      (Cnai : ic_next_in c + ic_avail_in c = cv_NI v)
      (Cno0 : 0 <= ic_next_out c)
      (Cao0 : 0 <= ic_avail_out c)
      (Cnao : ic_next_out c + ic_avail_out c = cv_NO v)
      (Cinb : forall i : Z, 0 <= i < cv_NI v -> 0 <= arr_get (ic_input c) i < 256)
      (Coutb : forall i : Z, 0 <= i < cv_NO v -> 0 <= arr_get (ic_outbuf c) i < 256)
      (Cti : 0 <= ic_total_in c < 2 ^ 64)
      (Cto : 0 <= ic_total_out c < 2 ^ 64)
      (Cad : 0 <= ic_adler c < 2 ^ 64)
      (Cdt : - 2 ^ 31 <= ic_data_type c < 2 ^ 31)
      (Hh1 : 0 <= ir_hold r1 < 2 ^ ir_bits r1)
      (NH : is_mode s <> HEAD)
      (NB : is_mode s <> BAD),
    let t : Z := (ir_hold r1 / 2 ^ 1) mod 2 ^ 2 in
    let lastv : Z := ir_hold r1 mod 2 ^ 1 in
    forall (Ht : 0 <= t < 4)
      (Hlastv : 0 <= lastv < 2)
      (Et : ir_hold r1 mod 2 ^ 3 / 2 ^ 1 = t)
      (El : ir_hold r1 mod 2 ^ 1 = lastv)
      (Hput : 0 <= ir_put r1 <= cv_NO v),
    let r' : iregs := r_drop3 r1 in
    forall (HM0 : LMEM v {| w_s := s; w_c := c; w_r := r' |} M),
    let s1 : inflate_state := iset_last s lastv in
    let M1 : word -> option byte := wbytes M (zw (cv_S v + 12)) (Z_to_le_bytes 4 lastv) in
    forall (HM1 : LMEM v {| w_s := s1; w_c := c; w_r := r' |} M1)
      (T2 : t <> 2)
      (T0 : t <> 0)
      (T1 : t <> 1),
    exists (R' : bvmap 5 word) (M' : word -> option byte) (pc' : Z), msteps s6u_segs (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x64c))) M s6u_rom) (mkst R' (Z_to_bv 64 pc') M' s6u_rom) /\ arm_post v {| w_s := s; w_c := c; w_r := r1 |} M (ARun () {| w_s := iset_mode s1 BAD; w_c := icset_msg c MSG_invalid_block_type; w_r := r' |}) R' M' pc'.
  Proof.
    intros v s c r1 R1 M C HM HRC HX HF G24 G9 G22 G18 G25 RI CI Hmode Hb3 Cret Csp CZP CS CI0 CP0 CWB Cflush CTOT0 Chooks Cnofast CoZ CoS CoI CoP CoW CfZ CfS CfI CfP CfW CZS CZI CZO CZW CSI CSP CSW CIP CIW CPW Csp47 CSb Mrod Msc Mlens Mwork Mcodes Mwin Minp Mout Mzs Mfr Moutc Mleftc Mmap_f Mmap_Z Mmap_S Mmap_P Mmap_W Fsv Fflush Flens Fnlens Fm16224 Fjtab Fbad Fin Fsane Ffl5 Fnext Fwork Fcodes Flenb Fdistb Mret Xwrap Xwbits Xlive Xflags Xin Xret Xmsg Xhd Xbk Xfg Xwrap_rng Xwbits_rng G2 G27 G13 G8 G11 G1 G3 G4 Rnx0 Rhv0 Rnh Rpt0 Rlf0 Rpl Rin Rout Routp Rbits Rhold Rhold64 Cil Col Cni0 Cai0 Cnai Cno0 Cao0 Cnao Cinb Coutb Cti Cto Cad Cdt Hh1 NH NB t lastv Ht Hlastv Et El Hput r' HM0 s1 M1 HM1 T2 T0 T1.
    (* [comment removed for export] *)
    assert (T3 : t = 3) by lia.
    arm_symexS ilS 40%nat [true; true] (@nil (option expr)) (@nil (Z * expr)) (@nil (nat * Z)) v r1 (@nil Z) NoVals (famA c s)
      (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x64c))) M s6u_rom) R' HR' Hfr Hms.
    44: (symex_auto; try arm_side).
    43: (symex_auto; try arm_side).
    42: (symex_auto; try arm_side).
    41: (symex_auto; try arm_side).
    40: (symex_auto; try arm_side).
    39: (symex_auto; try arm_side).
    38: (symex_auto; try arm_side).
    37: (symex_auto; try arm_side).
    36: (symex_auto; try arm_side).
    35: (symex_auto; try arm_side).
    34: (symex_auto; try arm_side).
    33: (symex_auto; try arm_side).
    32: (symex_auto; try arm_side).
    31: (symex_auto; try arm_side).
    30: (symex_auto; try arm_side).
    29: (symex_auto; try arm_side).
    28: (symex_auto; try arm_side).
    27: (symex_auto; try arm_side).
    26: (symex_auto; try arm_side).
    25: (symex_auto; try arm_side).
    24: (symex_auto; try arm_side).
    23: (symex_auto; try arm_side).
    22: (symex_auto; try arm_side).
    21: (symex_auto; try arm_side).
    20: (symex_auto; try arm_side).
    19: (symex_auto; try arm_side).
    18: (symex_auto; try arm_side).
    17: (symex_auto; try arm_side).
    16: (symex_auto; try arm_side).
    15: (symex_auto; try arm_side).
    14: (symex_auto; try arm_side).
    13: (symex_auto; try arm_side).
    12: (symex_auto; try arm_side).
    11: (symex_auto; try arm_side).
    10: (symex_auto; try arm_side).
    9: (symex_auto; try arm_side).
    8: (symex_auto; try arm_side).
    7: (symex_auto; try arm_side).
    6: (symex_auto; try arm_side).
    5: (symex_auto; try arm_side).
    4: (symex_auto; try arm_side).
    3: (symex_auto; try arm_side).
    2: (symex_auto; try arm_side).
    1: (symex_auto; try arm_side).
    set (M2 := wbytes M1 (zw (cv_ZP v + 48)) (Z_to_le_bytes 8 AddrU.a_inflate_8)).
    set (M3 := wbytes M2 (zw (cv_S v + 8)) (Z_to_le_bytes 4 16209)).
    set (c' := icset_msg c MSG_invalid_block_type).
    assert (HM2 : LMEM v (mkW s1 c' r') M2) by (exact (LMEM_store_msg v C s1 c r' M1 MSG_invalid_block_type HM1 Hput)).
    assert (HM3 : LMEM v (mkW (iset_mode s1 BAD) c' r') M3).
    { apply (LMEM_store_scalar v C s1 c' r' _ M2 8 _ HM2); [clear; lia | cbn; clear; lia | exact Hput | | st_eq | st_eq | st_eq | st_eq].
      apply (is6_upd_mode_h M2 (cv_S v) _ s1 BAD (lm_sc _ _ _ HM2)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    pose proof (icset_msg_facts c MSG_invalid_block_type) as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11).
    arm_disp C HM3 Hfr R2 Hms2 G26' Hfr2.
    exists R2, M3, (arm6_pc (is_mode (iset_mode s1 BAD))). split; [eapply msteps_trans; [| exact Hms2]; subst M3 M2 M1; rewrite El in Hms; by_run Hms|].
    cbn [arm_post]. split; [reflexivity|]. split; [| split; [subst s1; split; [reflexivity | split; reflexivity] |]].
    - split; [exact HM3|]. split; [subst M3 M2 M1; retc_tower C HRC|]. split.
      + apply (LX_step0 v s c r1 _ c' r' HX NH NB); subst s1 r' c'; try reflexivity; [live_mode_tac | exact Xret | rewrite F11; unfold MSG_invalid_block_type; lia | bk_side].
      + symex_reg HR' (25%bv : reg) as G22'. symex_reg HR' (19%bv : reg) as G18'.
        unfold LREG_arm, LVARS; cbn [w_r]. subst r'. cbn [r_drop3 ir_have ir_put ir_left ir_hold ir_bits ir_out ir_next irset_bits irset_hold].
        split; [lfix_close2 Hfr2 Hfr HR'|]. split; [| intros _; exact G26'].
        regs_via2 Hfr2 Hfr.
        * exact G22'.
        * rewrite G18'. rewrite szwrap32_small by (clear - Hb3 Rbits; lia). reflexivity.
    - subst M3 M2 M1.
      apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1)); [| lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
      apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1)); [| lia | clear - CZP; lia | clear - CZP; cbn; lia | right; right; left; clear; cbn; lia].
      apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1) M M); [apply MFRAME_refl | lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
  Qed.

  (** typedo_B_t1U: a tail of typedo_B_sim's proof below (typedo_B_sim calls it at the cut) as a named Section lemma
      (      Qed in the gate): the hypotheses the tail uses, in context order, with their context names, let-bound names
      as let binders. Generated by                                       (            's                  , lets kept)
      from a Show dump. *)
  Lemma typedo_B_t1U :
    forall (v : icv)
      (s : inflate_state)
      (c : icall)
      (r1 : iregs)
      (R1 : bvmap 5 word)
      (M : word -> option byte)
      (C : ictx v)
      (HM : LMEM v {| w_s := s; w_c := c; w_r := r1 |} M)
      (HRC : RETC v {| w_s := s; w_c := c; w_r := r1 |} M)
      (HX : LX v {| w_s := s; w_c := c; w_r := r1 |})
      (HF : LFIX v R1)
      (G24 : getr R1 23 = zw (ir_have (w_r {| w_s := s; w_c := c; w_r := r1 |})))
      (G9 : getr R1 9 = zw (cv_P0 v + ir_put (w_r {| w_s := s; w_c := c; w_r := r1 |})))
      (G22 : getr R1 25 = zw (ir_hold (w_r {| w_s := s; w_c := c; w_r := r1 |})))
      (G18 : getr R1 19 = zw (ir_bits (w_r {| w_s := s; w_c := c; w_r := r1 |})))
      (G25 : getr R1 26 = zw (cv_I0 v + ir_next (w_r {| w_s := s; w_c := c; w_r := r1 |})))
      (RI : RINV (cv_NI v) (cv_NO v) r1)
      (CI : CINV (cv_NI v) (cv_NO v) c)
      (Hmode : is_mode s = TYPE \/ is_mode s = TYPEDO)
      (Hb3 : 3 <= ir_bits r1)
      (Cret : ret_ok (getr (cv_R0 v) 1))
      (Csp : 458752 + 256 + 208 <= cv_sp v /\ cv_sp v < 2 ^ 63 /\ cv_sp v mod 16 = 0)
      (CZP : 0 < cv_ZP v /\ cv_ZP v + 112 < 2 ^ 63 /\ cv_ZP v mod 8 = 0)
      (CS : 0 < cv_S v /\ cv_S v + 7176 < 2 ^ 63 /\ cv_S v mod 16 = 0)
      (CI0 : 0 < cv_I0 v /\ cv_I0 v + cv_NI v < 2 ^ 63 /\ 4 <= cv_NI v < 2 ^ 31)
      (CP0 : 0 < cv_P0 v /\ cv_P0 v + cv_NO v < 2 ^ 63 /\ 0 <= cv_NO v < 2 ^ 31)
      (CWB : 0 <= cv_WB v /\ cv_WB v + cv_WN v < 2 ^ 63 /\ (cv_WN v = 0 /\ cv_WB v = 0 \/ 0 < cv_WN v <= 2 ^ 23 /\ 0 < cv_WB v /\ cv_WB v mod 16 = 0))
      (Cflush : 0 <= cv_flush v <= 6)
      (CTOT0 : 0 <= cv_TOT0 v < 2 ^ 64)
      (Chooks : 0 <= cv_fa v < 2 ^ 64 /\ 0 <= cv_ff v < 2 ^ 64 /\ 0 <= cv_opq v < 2 ^ 64)
      (Cnofast : True)
      (CoZ : offimg (cv_ZP v) 112)
      (CoS : offimg (cv_S v) 7176)
      (CoI : 0 < cv_NI v -> offimg (cv_I0 v) (cv_NI v))
      (CoP : 0 < cv_NO v -> offimg (cv_P0 v) (cv_NO v))
      (CoW : offimg (cv_WB v) (cv_WN v))
      (CfZ : sep (cv_sp v - 256 - 208) (256 + 208) (cv_ZP v) 112)
      (CfS : sep (cv_sp v - 256 - 208) (256 + 208) (cv_S v) 7176)
      (CfI : 0 < cv_NI v -> sep (cv_sp v - 256 - 208) (256 + 208) (cv_I0 v) (cv_NI v))
      (CfP : 0 < cv_NO v -> sep (cv_sp v - 256 - 208) (256 + 208) (cv_P0 v) (cv_NO v))
      (CfW : sep (cv_sp v - 256 - 208) (256 + 208) (cv_WB v) (cv_WN v))
      (CZS : sep (cv_ZP v) 112 (cv_S v) 7176)
      (CZI : sep (cv_ZP v) 112 (cv_I0 v) (cv_NI v))
      (CZO : sep (cv_ZP v) 112 (cv_P0 v) (cv_NO v))
      (CZW : sep (cv_ZP v) 112 (cv_WB v) (cv_WN v))
      (CSI : 0 < cv_NI v -> sep (cv_S v) 7176 (cv_I0 v) (cv_NI v))
      (CSP : 0 < cv_NO v -> sep (cv_S v) 7176 (cv_P0 v) (cv_NO v))
      (CSW : sep (cv_S v) 7176 (cv_WB v) (cv_WN v))
      (CIP : sep (cv_I0 v) (cv_NI v) (cv_P0 v) (cv_NO v))
      (CIW : 0 < cv_NI v -> sep (cv_I0 v) (cv_NI v) (cv_WB v) (cv_WN v))
      (CPW : 0 < cv_NO v -> sep (cv_P0 v) (cv_NO v) (cv_WB v) (cv_WN v))
      (Csp47 : cv_sp v <= 2 ^ 47)
      (CSb : cv_S v + 7176 <= cv_sp v - 256 - 208)
      (Mrod : rod6_clear M)
      (Msc : is6_scalars M (cv_S v) {| q_strm := cv_ZP v; q_window := cv_WB v |} (iset_head s (cv_hd v)))
      (Mlens : cells s6u_segs M (cv_S v + 168) 2 2 320 (arr_get (is_lens s)))
      (Mwork : cells s6u_segs M (cv_S v + 808) 2 2 288 (arr_get (is_work s)))
      (Mcodes : cells s6u_segs M (cv_S v + 1384) 4 4 1444 (arr_get (is_codes s)))
      (Mwin : cv_WN v <> 0 -> cells s6u_segs M (cv_WB v) 1 1 (cv_WN v) (arr_get (is_window s)))
      (Minp : cells s6u_segs M (cv_I0 v) 1 1 (cv_NI v) (arr_get (ic_input c)))
      (Mout : cells s6u_segs M (cv_P0 v) 1 1 (ir_put r1) (arr_get (ic_outbuf c)))
      (Mzs : izs6 v M c)
      (Mfr : iframe6 v M)
      (Moutc : cell s6u_segs M (cv_sp v - 256 + 88) 8 (ir_out r1))
      (Mleftc : cell s6u_segs M (cv_sp v - 256 + 112) 8 (ir_left r1))
      (Mmap_f : forall x : word, cv_sp v - 256 - 208 <= bv_unsigned x < cv_sp v - 256 - 208 + (256 + 208) -> M x <> None)
      (Mmap_Z : forall x : word, cv_ZP v <= bv_unsigned x < cv_ZP v + 112 -> M x <> None)
      (Mmap_S : forall x : word, cv_S v <= bv_unsigned x < cv_S v + 7176 -> M x <> None)
      (Mmap_P : forall x : word, cv_P0 v <= bv_unsigned x < cv_P0 v + cv_NO v -> M x <> None)
      (Mmap_W : cv_WN v <> 0 -> forall x : word, cv_WB v <= bv_unsigned x < cv_WB v + cv_WN v -> M x <> None)
      (Fsv : forall r o : Z, In (r, o) saved_slots -> cell s6u_segs M (cv_sp v - 256 + o) 8 (bv_unsigned (getr (cv_R0 v) (Z_to_bv 5 r))))
      (Fflush : cell s6u_segs M (cv_sp v - 256 + 136) 8 (cv_flush v))
      (Flens : cell s6u_segs M (cv_sp v - 256 + 128) 8 (cv_S v + 168))
      (Fnlens : cell s6u_segs M (cv_sp v - 256 + 120) 8 (- (cv_S v + 169)))
      (Fm16224 : cell s6u_segs M (cv_sp v - 256 + 104) 8 (-16180))
      (Fjtab : cell s6u_segs M (cv_sp v - 256 + 96) 8 AddrU.a_inflate_1)
      (Fbad : cell s6u_segs M (cv_sp v - 256 + 80) 8 16209)
      (Fin : cell s6u_segs M (cv_sp v - 256 + 72) 8 (cv_NI v - 4))
      (Fsane : cell s6u_segs M (cv_sp v - 256 + 56) 8 (cv_S v + 7160))
      (Ffl5 : cell s6u_segs M (cv_sp v - 256 + 48) 8 (cv_flush v - 5))
      (Fnext : cell s6u_segs M (cv_sp v - 256 + 40) 8 (cv_S v + 160))
      (Fwork : cell s6u_segs M (cv_sp v - 256 + 32) 8 (cv_S v + 808))
      (Fcodes : cell s6u_segs M (cv_sp v - 256 + 24) 8 (cv_S v + 1384))
      (Flenb : cell s6u_segs M (cv_sp v - 256 + 16) 8 (cv_S v + 136))
      (Fdistb : cell s6u_segs M (cv_sp v - 256 + 8) 8 (cv_S v + 140))
      (Mret : cell s6u_segs M (cv_sp v - 256 + 64) 8 (ir_ret r1))
      (Xwrap : id (((is_wrap s = 5 \/ is_wrap s = 1) \/ is_wrap s = 0 /\ 8 <= is_wbits s) \/ is_wrap s = 2 \/ is_wrap s = 3 \/ is_wrap s = 6 \/ is_wrap s = 7))
      (Xwbits : id ((is_wbits s = 0 /\ (is_mode s = HEAD \/ is_mode s = BAD) \/ 8 <= is_wbits s <= 23) /\ (cv_WN v = 0 \/ 1 <= is_wbits s /\ cv_WN v = 2 ^ is_wbits s)))
      (Xlive : live_mode (is_mode s))
      (Xflags : id (is_flags s = 0 \/ is_flags s = -1 /\ (is_mode s = HEAD \/ is_mode s = BAD) /\ ir_out r1 = ir_left r1 \/ is_flags s = -1 /\ is_wrap s = 0 \/ (is_wrap s = 2 \/ is_wrap s = 3 \/ is_wrap s = 6 \/ is_wrap s = 7) /\ - 2 ^ 31 <= is_flags s < 2 ^ 31))
      (Xin : ir_in r1 = cv_NI v)
      (Xret : - 2 ^ 31 <= ir_ret r1 < 2 ^ 31)
      (Xmsg : -1 <= ic_msg c <= 27)
      (Xhd : is_havedict s = 0 \/ is_havedict s = 1)
      (Xbk : bk_ok (is_mode s) (is_back s))
      (Xfg : id (is_mode s = FLAGS -> is_wrap s = 2 \/ is_wrap s = 3 \/ is_wrap s = 6 \/ is_wrap s = 7))
      (Xwrap_rng : 0 <= is_wrap s <= 7)
      (Xwbits_rng : 0 <= is_wbits s <= 23)
      (G2 : getr R1 2 = zw (cv_sp v - 256))
      (G27 : getr R1 8 = zw (cv_S v))
      (G13 : getr R1 13 = zw (cv_ZP v))
      (G8 : getr R1 18 = zw (cv_ZP v))
      (G11 : getr R1 11 = zw (cv_flush v))
      (G1 : getr R1 1 = zw 16209)
      (G3 : getr R1 3 = getr (cv_R0 v) 3)
      (G4 : getr R1 4 = getr (cv_R0 v) 4)
      (Rnx0 : 0 <= ir_next r1)
      (Rhv0 : 0 <= ir_have r1)
      (Rnh : ir_next r1 + ir_have r1 = cv_NI v)
      (Rpt0 : 0 <= ir_put r1)
      (Rlf0 : 0 <= ir_left r1)
      (Rpl : ir_put r1 + ir_left r1 = cv_NO v)
      (Rin : ir_in r1 = cv_NI v)
      (Rout : ir_left r1 <= ir_out r1 <= cv_NO v)
      (Routp : ir_out r1 - ir_left r1 <= ir_put r1)
      (Rbits : 0 <= ir_bits r1 < 64)
      (Rhold : 0 <= ir_hold r1 < 2 ^ ir_bits r1)
      (Rhold64 : 0 <= ir_hold r1 < 2 ^ 64)
      (Cil : arr_len (ic_input c) = cv_NI v)
      (Col : arr_len (ic_outbuf c) = cv_NO v)
      (Cni0 : 0 <= ic_next_in c)
      (Cai0 : 0 <= ic_avail_in c)
      (Cnai : ic_next_in c + ic_avail_in c = cv_NI v)
      (Cno0 : 0 <= ic_next_out c)
      (Cao0 : 0 <= ic_avail_out c)
      (Cnao : ic_next_out c + ic_avail_out c = cv_NO v)
      (Cinb : forall i : Z, 0 <= i < cv_NI v -> 0 <= arr_get (ic_input c) i < 256)
      (Coutb : forall i : Z, 0 <= i < cv_NO v -> 0 <= arr_get (ic_outbuf c) i < 256)
      (Cti : 0 <= ic_total_in c < 2 ^ 64)
      (Cto : 0 <= ic_total_out c < 2 ^ 64)
      (Cad : 0 <= ic_adler c < 2 ^ 64)
      (Cdt : - 2 ^ 31 <= ic_data_type c < 2 ^ 31)
      (Hh1 : 0 <= ir_hold r1 < 2 ^ ir_bits r1)
      (NH : is_mode s <> HEAD)
      (NB : is_mode s <> BAD),
    let t : Z := (ir_hold r1 / 2 ^ 1) mod 2 ^ 2 in
    let lastv : Z := ir_hold r1 mod 2 ^ 1 in
    forall (Ht : 0 <= t < 4)
      (Hlastv : 0 <= lastv < 2)
      (Et : ir_hold r1 mod 2 ^ 3 / 2 ^ 1 = t)
      (El : ir_hold r1 mod 2 ^ 1 = lastv)
      (Hput : 0 <= ir_put r1 <= cv_NO v),
    let r' : iregs := r_drop3 r1 in
    forall (HM0 : LMEM v {| w_s := s; w_c := c; w_r := r' |} M),
    let s1 : inflate_state := iset_last s lastv in
    let M1 : word -> option byte := wbytes M (zw (cv_S v + 12)) (Z_to_le_bytes 4 lastv) in
    forall (HM1 : LMEM v {| w_s := s1; w_c := c; w_r := r' |} M1)
      (T2 : t <> 2)
      (T0 : t <> 0),
    exists (R' : bvmap 5 word) (M' : word -> option byte) (pc' : Z), msteps s6u_segs (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x64c))) M s6u_rom) (mkst R' (Z_to_bv 64 pc') M' s6u_rom) /\ arm_post v {| w_s := s; w_c := c; w_r := r1 |} M (if t =? 1 then if cv_flush v =? Z_TREES then ALeave {| w_s := iset_mode (fixedtables s1) LEN_; w_c := c; w_r := r' |} else ARun () {| w_s := iset_mode (fixedtables s1) LEN_; w_c := c; w_r := r' |} else ARun () {| w_s := iset_mode s1 BAD; w_c := icset_msg c MSG_invalid_block_type; w_r := r' |}) R' M' pc'.
  Proof.
    intros v s c r1 R1 M C HM HRC HX HF G24 G9 G22 G18 G25 RI CI Hmode Hb3 Cret Csp CZP CS CI0 CP0 CWB Cflush CTOT0 Chooks Cnofast CoZ CoS CoI CoP CoW CfZ CfS CfI CfP CfW CZS CZI CZO CZW CSI CSP CSW CIP CIW CPW Csp47 CSb Mrod Msc Mlens Mwork Mcodes Mwin Minp Mout Mzs Mfr Moutc Mleftc Mmap_f Mmap_Z Mmap_S Mmap_P Mmap_W Fsv Fflush Flens Fnlens Fm16224 Fjtab Fbad Fin Fsane Ffl5 Fnext Fwork Fcodes Flenb Fdistb Mret Xwrap Xwbits Xlive Xflags Xin Xret Xmsg Xhd Xbk Xfg Xwrap_rng Xwbits_rng G2 G27 G13 G8 G11 G1 G3 G4 Rnx0 Rhv0 Rnh Rpt0 Rlf0 Rpl Rin Rout Routp Rbits Rhold Rhold64 Cil Col Cni0 Cai0 Cnai Cno0 Cao0 Cnao Cinb Coutb Cti Cto Cad Cdt Hh1 NH NB t lastv Ht Hlastv Et El Hput r' HM0 s1 M1 HM1 T2 T0.
    destruct (Z.eqb_spec t 1) as [T1|T1].
    { (* [comment removed for export] *)
      (* zlib 1.4 (                 , after flush's 1.4 text below): the fixed tables are set by a CALL to
         inflate_fixed(state), with UBSan's null and 8-alignment checks on state; both branches walk through it *)
      assert (CS8 : cv_S v mod 8 = 0).
      { clear - CS. destruct CS as (_ & _ & H16). apply Z.mod_divide in H16; [|lia]. destruct H16 as [k Hk]. rewrite Hk.
        replace (k * 16) with ((k * 2) * 8) by lia. apply Z.mod_mul. lia. }
      assert (HS7 : Z.land (cv_S v) 7 = 0) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; exact CS8).
      destruct (Z.eqb_spec (cv_flush v) Z_TREES) as [F6|F6].
      { (* E8c (      ): fixed tables with Z_TREES: the 2 type bits dropped, then the leave (+ 0x2818 -> + 0x2564) *)
        exact (typedo_B_f6U v s c r1 R1 M C HM HRC HX HF G24 G9 G22 G18 G25 RI CI Hmode Hb3 Cret Csp CZP CS CI0 CP0 CWB Cflush CTOT0 Chooks Cnofast CoZ CoS CoI CoP CoW CfZ CfS CfI CfP CfW CZS CZI CZO CZW CSI CSP CSW CIP CIW CPW Csp47 CSb Mrod Msc Mlens Mwork Mcodes Mwin Minp Mout Mzs Mfr Moutc Mleftc Mmap_f Mmap_Z Mmap_S Mmap_P Mmap_W Fsv Fflush Flens Fnlens Fm16224 Fjtab Fbad Fin Fsane Ffl5 Fnext Fwork Fcodes Flenb Fdistb Mret Xwrap Xwbits Xlive Xflags Xin Xret Xmsg Xhd Xbk Xfg Xwrap_rng Xwbits_rng G2 G27 G13 G8 G11 G1 G3 G4 Rnx0 Rhv0 Rnh Rpt0 Rlf0 Rpl Rin Rout Routp Rbits Rhold Rhold64 Cil Col Cni0 Cai0 Cnai Cno0 Cao0 Cnao Cinb Coutb Cti Cto Cad Cdt Hh1 NH NB Ht Hlastv Et El Hput HM0 HM1 T2 T0 T1 CS8 HS7 F6).
              }
        exact (typedo_B_nf6U v s c r1 R1 M C HM HRC HX HF G24 G9 G22 G18 G25 RI CI Hmode Hb3 Cret Csp CZP CS CI0 CP0 CWB Cflush CTOT0 Chooks Cnofast CoZ CoS CoI CoP CoW CfZ CfS CfI CfP CfW CZS CZI CZO CZW CSI CSP CSW CIP CIW CPW Csp47 CSb Mrod Msc Mlens Mwork Mcodes Mwin Minp Mout Mzs Mfr Moutc Mleftc Mmap_f Mmap_Z Mmap_S Mmap_P Mmap_W Fsv Fflush Flens Fnlens Fm16224 Fjtab Fbad Fin Fsane Ffl5 Fnext Fwork Fcodes Flenb Fdistb Mret Xwrap Xwbits Xlive Xflags Xin Xret Xmsg Xhd Xbk Xfg Xwrap_rng Xwbits_rng G2 G27 G13 G8 G11 G1 G3 G4 Rnx0 Rhv0 Rnh Rpt0 Rlf0 Rpl Rin Rout Routp Rbits Rhold Rhold64 Cil Col Cni0 Cai0 Cnai Cno0 Cao0 Cnao Cinb Coutb Cti Cto Cad Cdt Hh1 NH NB Ht Hlastv Et El Hput HM0 HM1 T2 T0 T1 CS8 HS7 F6).
      }
        exact (typedo_B_t3U v s c r1 R1 M C HM HRC HX HF G24 G9 G22 G18 G25 RI CI Hmode Hb3 Cret Csp CZP CS CI0 CP0 CWB Cflush CTOT0 Chooks Cnofast CoZ CoS CoI CoP CoW CfZ CfS CfI CfP CfW CZS CZI CZO CZW CSI CSP CSW CIP CIW CPW Csp47 CSb Mrod Msc Mlens Mwork Mcodes Mwin Minp Mout Mzs Mfr Moutc Mleftc Mmap_f Mmap_Z Mmap_S Mmap_P Mmap_W Fsv Fflush Flens Fnlens Fm16224 Fjtab Fbad Fin Fsane Ffl5 Fnext Fwork Fcodes Flenb Fdistb Mret Xwrap Xwbits Xlive Xflags Xin Xret Xmsg Xhd Xbk Xfg Xwrap_rng Xwbits_rng G2 G27 G13 G8 G11 G1 G3 G4 Rnx0 Rhv0 Rnh Rpt0 Rlf0 Rpl Rin Rout Routp Rbits Rhold Rhold64 Cil Col Cni0 Cai0 Cnai Cno0 Cao0 Cnao Cinb Coutb Cti Cto Cad Cdt Hh1 NH NB Ht Hlastv Et El Hput HM0 HM1 T2 T0 T1).
  Qed.

  Lemma typedo_B_sim : forall v s c r1 R1 M,
    ictx v -> LMEM v (mkW s c r1) M -> RETC v (mkW s c r1) M -> LX v (mkW s c r1) -> JREG v (mkW s c r1) R1 ->
    RINV (cv_NI v) (cv_NO v) r1 -> CINV (cv_NI v) (cv_NO v) c ->
    (is_mode s = TYPE \/ is_mode s = TYPEDO) -> 3 <= ir_bits r1 ->
    exists R' M' pc',
      msteps s6u_segs (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x64c))) M s6u_rom) (mkst R' (Z_to_bv 64 pc') M' s6u_rom)
      /\ arm_post v (mkW s c r1) M (typedo_B (cv_flush v) (mkW s c r1)) R' M' pc'.
  Proof.
    intros v s c r1 R1 M C HM HRC HX HJ RI CI Hmode Hb3.
    destruct HJ as (HF & G24 & G9 & G22 & G18 & G25).
    open_ictx C. open_lmem HM. open_frame Mfr. open_retc HRC. open_lx HX. open_fix HF. open_rinv RI. open_cinv CI.
    pose proof Rhold as Hh1.
    unfold mapped in *.
    assert (NH : is_mode s <> HEAD) by (clear - Hmode; destruct Hmode as [E|E]; rewrite E; cbv; discriminate).
    assert (NB : is_mode s <> BAD) by (clear - Hmode; destruct Hmode as [E|E]; rewrite E; cbv; discriminate).
    unfold typedo_B. cbn [w_s w_c w_r].
    set (t := (ir_hold r1 / 2 ^ 1) mod 2 ^ 2). set (lastv := ir_hold r1 mod 2 ^ 1).
    assert (Ht : 0 <= t < 4) by (subst t; apply Z.mod_pos_bound; lia).
    assert (Hlastv : 0 <= lastv < 2) by (subst lastv; apply Z.mod_pos_bound; lia).
    (* [comment removed for export] *)
    assert (Et : (ir_hold r1 mod 2 ^ 3) / 2 ^ 1 = t).
    { subst t. clear - Hh1. rewrite <- (Z.mod_small ((ir_hold r1 mod 2 ^ 3) / 2 ^ 1) (2 ^ 2)).
      2:{ split; [apply Z.div_pos; [apply Z.mod_pos_bound|]; lia|]. apply Z.div_lt_upper_bound; [lia|]. change (2 ^ 1 * 2 ^ 2) with (2 ^ 3). apply Z.mod_pos_bound; lia. }
      rewrite <- !Z.shiftr_div_pow2 by lia. rewrite <- !Z.land_ones by lia.
      apply Z.bits_inj'. intros n Hn. rewrite !Z.land_spec, !Z.shiftr_spec, Z.land_spec by lia.
      destruct (Z_lt_le_dec n 2).
      - rewrite !Z.ones_spec_low by lia. rewrite !andb_true_r. reflexivity.
      - rewrite (Z.ones_spec_high 2 n) by lia. rewrite !andb_false_r. reflexivity. }
    assert (El : ir_hold r1 mod 2 ^ 1 = lastv) by reflexivity.
    assert (Hput : 0 <= ir_put r1 <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    (* [comment removed for export] *)
    set (r' := r_drop3 r1).
    assert (HM0 : LMEM v (mkW s c r') M) by (apply (LMEM_regs v s c r1 c r' M HM); reflexivity).
    set (s1 := iset_last s lastv).
    set (M1 := wbytes M (zw (cv_S v + 12)) (Z_to_le_bytes 4 lastv)).
    assert (HM1 : LMEM v (mkW s1 c r') M1).
    { apply (LMEM_store_scalar v C s c r' s1 M 12 _ HM0); [clear; lia | cbn; clear; lia | exact Hput | | st_eq | st_eq | st_eq | st_eq].
      apply (is6_upd_last_h M (cv_S v) _ s lastv Msc); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    (* [comment removed for export] *)
    destruct (Z.eqb_spec t 2) as [T2|T2].
    { (* [comment removed for export] *)
      replace (t =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
      replace (t =? 1) with false by (symmetry; apply Z.eqb_neq; lia).
      arm_symexS ilS 30%nat [true; false] (@nil (option expr)) (@nil (Z * expr)) (@nil (nat * Z)) v r1 (@nil Z) NoVals (famA c s)
        (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x64c))) M s6u_rom) R' HR' Hfr Hms.
      42: (symex_auto; try arm_side).
      41: (symex_auto; try arm_side).
      40: (symex_auto; try arm_side).
      39: (symex_auto; try arm_side).
      38: (symex_auto; try arm_side).
      37: (symex_auto; try arm_side).
      36: (symex_auto; try arm_side).
      35: (symex_auto; try arm_side).
      34: (symex_auto; try arm_side).
      33: (symex_auto; try arm_side).
      32: (symex_auto; try arm_side).
      31: (symex_auto; try arm_side).
      30: (symex_auto; try arm_side).
      29: (symex_auto; try arm_side).
      28: (symex_auto; try arm_side).
      27: (symex_auto; try arm_side).
      26: (symex_auto; try arm_side).
      25: (symex_auto; try arm_side).
      24: (symex_auto; try arm_side).
      23: (symex_auto; try arm_side).
      22: (symex_auto; try arm_side).
      21: (symex_auto; try arm_side).
      20: (symex_auto; try arm_side).
      19: (symex_auto; try arm_side).
      18: (symex_auto; try arm_side).
      17: (symex_auto; try arm_side).
      16: (symex_auto; try arm_side).
      15: (symex_auto; try arm_side).
      14: (symex_auto; try arm_side).
      13: (symex_auto; try arm_side).
      12: (symex_auto; try arm_side).
      11: (symex_auto; try arm_side).
      10: (symex_auto; try arm_side).
      9: (symex_auto; try arm_side).
      8: (symex_auto; try arm_side).
      7: (symex_auto; try arm_side).
      6: (symex_auto; try arm_side).
      5: (symex_auto; try arm_side).
      4: (symex_auto; try arm_side).
      3: (symex_auto; try arm_side).
      2: (symex_auto; try arm_side).
      1: (symex_auto; try arm_side).
      set (M2 := wbytes M1 (zw (cv_S v + 8)) (Z_to_le_bytes 4 16196)).
      assert (HM2 : LMEM v (mkW (iset_mode s1 TABLE) c r') M2).
      { apply (LMEM_store_scalar v C s1 c r' _ M1 8 _ HM1); [clear; lia | cbn; clear; lia | exact Hput | | st_eq | st_eq | st_eq | st_eq].
        apply (is6_upd_mode_h M1 (cv_S v) _ s1 TABLE (lm_sc _ _ _ HM1)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
      arm_disp C HM2 Hfr R2 Hms2 G26' Hfr2.
      exists R2, M2, (arm6_pc (is_mode (iset_mode s1 TABLE))). split; [eapply msteps_trans; [| exact Hms2]; subst M2 M1; rewrite El in Hms; by_run Hms|].
      cbn [arm_post]. split; [reflexivity|]. split; [| split; [subst s1; split; [reflexivity | split; reflexivity] |]].
      - split; [exact HM2|]. split; [subst M2 M1; retc_tower C HRC|]. split.
        + apply (LX_step0 v s c r1 _ c r' HX NH NB); subst s1 r'; try reflexivity; [live_mode_tac | exact Xret | exact Xmsg | bk_side].
        + symex_reg HR' (25%bv : reg) as G22'. symex_reg HR' (19%bv : reg) as G18'.
          unfold LREG_arm, LVARS; cbn [w_r]. subst r'. cbn [r_drop3 ir_have ir_put ir_left ir_hold ir_bits ir_out ir_next irset_bits irset_hold].
          split; [lfix_close2 Hfr2 Hfr HR'|]. split; [| intros _; exact G26'].
          regs_via2 Hfr2 Hfr.
          * exact G22'.
          * rewrite G18'. rewrite szwrap32_small by (clear - Hb3 Rbits; lia). reflexivity.
      - subst M2 M1.
        apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1)); [| lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
        apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1) M M); [apply MFRAME_refl | lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia]. }
    destruct (Z.eqb_spec t 0) as [T0|T0].
    { (* [comment removed for export] *)
      replace (t =? 1) with false by (symmetry; apply Z.eqb_neq; lia).
      arm_symexS ilS 30%nat [false; false] (@nil (option expr)) (@nil (Z * expr)) (@nil (nat * Z)) v r1 (@nil Z) NoVals (famA c s)
        (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x64c))) M s6u_rom) R' HR' Hfr Hms.
      42: (symex_auto; try arm_side).
      41: (symex_auto; try arm_side).
      40: (symex_auto; try arm_side).
      39: (symex_auto; try arm_side).
      38: (symex_auto; try arm_side).
      37: (symex_auto; try arm_side).
      36: (symex_auto; try arm_side).
      35: (symex_auto; try arm_side).
      34: (symex_auto; try arm_side).
      33: (symex_auto; try arm_side).
      32: (symex_auto; try arm_side).
      31: (symex_auto; try arm_side).
      30: (symex_auto; try arm_side).
      29: (symex_auto; try arm_side).
      28: (symex_auto; try arm_side).
      27: (symex_auto; try arm_side).
      26: (symex_auto; try arm_side).
      25: (symex_auto; try arm_side).
      24: (symex_auto; try arm_side).
      23: (symex_auto; try arm_side).
      22: (symex_auto; try arm_side).
      21: (symex_auto; try arm_side).
      20: (symex_auto; try arm_side).
      19: (symex_auto; try arm_side).
      18: (symex_auto; try arm_side).
      17: (symex_auto; try arm_side).
      16: (symex_auto; try arm_side).
      15: (symex_auto; try arm_side).
      14: (symex_auto; try arm_side).
      13: (symex_auto; try arm_side).
      12: (symex_auto; try arm_side).
      11: (symex_auto; try arm_side).
      10: (symex_auto; try arm_side).
      9: (symex_auto; try arm_side).
      8: (symex_auto; try arm_side).
      7: (symex_auto; try arm_side).
      6: (symex_auto; try arm_side).
      5: (symex_auto; try arm_side).
      4: (symex_auto; try arm_side).
      3: (symex_auto; try arm_side).
      2: (symex_auto; try arm_side).
      1: (symex_auto; try arm_side).
      set (M2 := wbytes M1 (zw (cv_S v + 8)) (Z_to_le_bytes 4 16193)).
      assert (HM2 : LMEM v (mkW (iset_mode s1 STORED) c r') M2).
      { apply (LMEM_store_scalar v C s1 c r' _ M1 8 _ HM1); [clear; lia | cbn; clear; lia | exact Hput | | st_eq | st_eq | st_eq | st_eq].
        apply (is6_upd_mode_h M1 (cv_S v) _ s1 STORED (lm_sc _ _ _ HM1)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
      arm_disp C HM2 Hfr R2 Hms2 G26' Hfr2.
      exists R2, M2, (arm6_pc (is_mode (iset_mode s1 STORED))). split; [eapply msteps_trans; [| exact Hms2]; subst M2 M1; rewrite El in Hms; by_run Hms|].
      cbn [arm_post]. split; [reflexivity|]. split; [| split; [subst s1; split; [reflexivity | split; reflexivity] |]].
      - split; [exact HM2|]. split; [subst M2 M1; retc_tower C HRC|]. split.
        + apply (LX_step0 v s c r1 _ c r' HX NH NB); subst s1 r'; try reflexivity; [live_mode_tac | exact Xret | exact Xmsg | bk_side].
        + symex_reg HR' (25%bv : reg) as G22'. symex_reg HR' (19%bv : reg) as G18'.
          unfold LREG_arm, LVARS; cbn [w_r]. subst r'. cbn [r_drop3 ir_have ir_put ir_left ir_hold ir_bits ir_out ir_next irset_bits irset_hold].
          split; [lfix_close2 Hfr2 Hfr HR'|]. split; [| intros _; exact G26'].
          regs_via2 Hfr2 Hfr.
          * exact G22'.
          * rewrite G18'. rewrite szwrap32_small by (clear - Hb3 Rbits; lia). reflexivity.
      - subst M2 M1.
        apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1)); [| lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
        apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1) M M); [apply MFRAME_refl | lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia]. }
        exact (typedo_B_t1U v s c r1 R1 M C HM HRC HX HF G24 G9 G22 G18 G25 RI CI Hmode Hb3 Cret Csp CZP CS CI0 CP0 CWB Cflush CTOT0 Chooks Cnofast CoZ CoS CoI CoP CoW CfZ CfS CfI CfP CfW CZS CZI CZO CZW CSI CSP CSW CIP CIW CPW Csp47 CSb Mrod Msc Mlens Mwork Mcodes Mwin Minp Mout Mzs Mfr Moutc Mleftc Mmap_f Mmap_Z Mmap_S Mmap_P Mmap_W Fsv Fflush Flens Fnlens Fm16224 Fjtab Fbad Fin Fsane Ffl5 Fnext Fwork Fcodes Flenb Fdistb Mret Xwrap Xwbits Xlive Xflags Xin Xret Xmsg Xhd Xbk Xfg Xwrap_rng Xwbits_rng G2 G27 G13 G8 G11 G1 G3 G4 Rnx0 Rhv0 Rnh Rpt0 Rlf0 Rpl Rin Rout Routp Rbits Rhold Rhold64 Cil Col Cni0 Cai0 Cnai Cno0 Cao0 Cnao Cinb Coutb Cti Cto Cad Cdt Hh1 NH NB Ht Hlastv Et El Hput HM0 HM1 T2 T0).
  Qed.
End ArmTYPE.
End FXG.
End InflA_Type.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate InflateInv InflateInvKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import IS6 InflRod6 InflCtx6 InflArmLib6. Import InflA_Type.
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
(*           (    , ENGINE rows, text-local): E1/SymEx2Tac's symex with its side goals LEFT OPEN (the same normalisations,
   no symex_auto), so that the caller proves them one per sentence; the engine itself is unchanged. *)
Local Ltac symexS segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 ms R HR Hfr Hms :=
  symex_closed C; symex_closed dirs; symex_closed rds; symex_closed pins; symex_closed vbx;
  symex_closed decl;
  lazymatch ms with
  | mkst ?regs ?pcw ?mem ?rom =>
    let pcz := lazymatch pcw with
               | zw ?z => z | Z_to_bv 64 ?z => z
               | _ => StepTac.vm_eval (bv_unsigned pcw) end in
    let nv := symex_len pvals in
    let sok := symex_decl2 segs C fuel dirs rds pins vbx decl nv pcz in
    let ss0 := constr:(entry_state pcz pins vbx nv sok) in
    let res := eval vm_compute in (run segs C fuel true dirs rds ss0 []) in
    lazymatch res with
    | (?ss1, ?scs) =>
      let scsr := eval vm_compute in (rev scs) in
      let EE := constr:(mkE regs (pvals ++ rvals) F1 F2) in
      let Hsc := fresh "Hsc" in
      let Hpins := fresh "Hpins" in
      let Hvb := fresh "Hvb" in
      let Hfb := fresh "Hfb" in
      let Hsok := fresh "Hsok" in
      let Hinv := fresh "Hinv" in
      assert (Hsc : scs_denot segs mem EE scsr);
      [ unfold scs_denot;
        repeat first [ apply Forall_nil | apply Forall_cons ];
        symex_cbn
      | let Hsc0 := fresh "Hsc0" in
        assert (Hsc0 : scs_denot segs mem EE scs)
          by (unfold scs_denot in Hsc |- *; apply Forall_of_rev; exact Hsc);
        clear Hsc; rename Hsc0 into Hsc;
        assert (Hpins : pins_ok EE regs pins);
        [ cbn [pins_ok];
          repeat match goal with
                 | |- context [reg_of_nat (Z.to_nat ?z)] =>
                     let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
                     change (reg_of_nat (Z.to_nat z)) with n
                 end;
          symex_cbn;
          repeat match goal with |- _ /\ _ => split end; try exact I
        | assert (Hvb : vb_goals EE vbx);
          [ cbn [vb_goals]; symex_cbn;
            repeat match goal with |- _ /\ _ => split end; try exact I
          | let fbv := eval vm_compute in (c_fb C) in
            assert (Hfb : fb_goals EE fbv);
            [ cbn [fb_goals]; symex_cbn;
              repeat match goal with |- _ /\ _ => split end; try exact I;
              try (intros; symex_cbn; solve [auto | split; auto | lia])
            | assert (Hsok : rg_goals segs mem EE sok);
              [ cbn [rg_goals];
                repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
                unfold rg_goal; cbn [fst snd]; symex_cbn;
                repeat match goal with
                       | |- context [Z.to_nat ?e] =>
                           let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
                       end
              | destruct (symex_sound segs C fuel dirs rds pins vbx sok regs pvals rvals F1 F2 pcz pcw mem rom
                          ss1 scs
                          ltac:(vm_compute; reflexivity)
                          ltac:(reflexivity)
                          ltac:(first [ reflexivity | apply bv_eq; vm_compute; reflexivity ])
                          Hsc Hpins Hvb Hfb Hsok)
                as (R & HR & Hfr & Hinv & Hms);
              clear Hsc Hpins Hvb Hfb Hsok;
              let ch := eval vm_compute in (changed (sr_pins pins sr_id) (s_regs ss1)) in
              change (changed (sr_pins pins sr_id) (s_regs ss1)) with ch in Hfr;
              cbn [s_regs s_pc s_log] in HR, Hms, Hinv;
              symex_cbn_in Hms; symex_pc_lit_in Hms
            ] ] ] ] ]
    end
  end.
Local Ltac arm_symexPS P C fuel dirs rds xpins xvb v r xvals rvals Fam ms R HR Hfr Hms :=
  let pins := eval vm_compute in (P ++ xpins) in
  let vb := eval vm_compute in (arm_vb ++ xvb) in
  let pv := eval cbn [arm_pvals app] in (arm_pvals v r ++ xvals) in
  symexS s6u_segs C fuel dirs rds pins vb NoRegions pv rvals Fam F0' ms R HR Hfr Hms.
Local Ltac arm_symexS C fuel dirs rds xpins xvb v r xvals rvals Fam ms R HR Hfr Hms :=
  arm_symexPS arm_pins C fuel dirs rds xpins xvb v r xvals rvals Fam ms R HR Hfr Hms.
Local Ltac st_eq :=
  first [ lazymatch goal with |- ?f ?l = ?f ?r => generalize r; clear; intros X; destruct X; reflexivity end
        | reflexivity ].
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section ArmTYPE2.

  (* [comment removed for export] *)
  Lemma typedo_core : forall v s c r R M,
    ictx v -> (is_mode s = TYPE \/ is_mode s = TYPEDO) ->
    ENTRY v (mkW s c r) R M -> pinvc (cv_NI v) (cv_NO v) (cv_WN v) (cv_TOT0 v) (mkW s c r) ->
    exists R' M' pc',
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x5ec))) M s6u_rom) (mkst R' (Z_to_bv 64 pc') M' s6u_rom)
      /\ arm_post v (mkW s c r) M (arm_TYPEDO ivar_16 (cv_flush v) (mkW s c r)) R' M' pc'.
  Proof.
    intros v s c r R M C Hmode HE HP. pose proof HE as HE0. destruct HE as (HM & HRC & HX & (HF & HV & G26)).
    arm_begin C HM HRC HX HF HV HP.
    assert (NH : is_mode s <> HEAD) by (clear - Hmode; destruct Hmode as [E|E]; rewrite E; cbv; discriminate).
    assert (NB : is_mode s <> BAD) by (clear - Hmode; destruct Hmode as [E|E]; rewrite E; cbv; discriminate).
    pose proof (is6_last_h _ _ _ _ Msc) as C12.
    assert (Hlr : - 2 ^ 31 <= is_last s < 2 ^ 31) by (destruct SR as (_ & H & _); exact H).
    destruct (Z.eq_dec (is_last s) 0) as [Hlast|Hlast].
    - (* [comment removed for export] *)
      destruct (typedo_A v s c r R M C HE0 HP Hlast) as (R1 & HA).
      destruct (NEEDBITS 3 (mkW s c r)) as [[] [s1 c1 r1] | w1 | rc w1] eqn:HN; [| | destruct HA].
      + destruct HA as (Hms1 & HJ & Hb3 & RI1 & Es & Ec & Eput & Eleft & Eout & Ein & Eret). cbn [w_s w_c w_r] in *. subst s1 c1.
        clear Rnx0 Rhv0 Rnh Rpt0 Rlf0 Rpl Rin Rout Routp Rbits Rhold Rhold64. open_rinv RI1.
        rewrite (arm_TYPEDO_run (cv_flush v) s c r s c r1 Hlast HN ltac:(clear - Hb3 Rbits; lia) Rhold).
        assert (HM1 : LMEM v (mkW s c r1) M) by (apply (LMEM_regs v s c r c r1 M HM); first [assumption | symmetry; assumption | reflexivity]).
        assert (HRC1 : RETC v (mkW s c r1) M) by (eapply RETC_regs; [exact HRC | cbn [w_r]; exact Eret]).
        assert (HX1 : LX v (mkW s c r1)) by (apply (LX_step0 v s c r s c r1 HX NH NB); try reflexivity; [exact Xlive | exact Ein | rewrite Eret; exact Xret | exact Xmsg | bk_side]).
        destruct (typedo_B_sim v s c r1 R1 M C HM1 HRC1 HX1 HJ RI1 CI Hmode Hb3) as (R' & M' & pc' & Hms2 & HPOST).
        exists R', M', pc'. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
        apply (arm_post_rebase v s c r c r1); [symmetry; exact Eput | exact HPOST].
      + destruct HA as (Hms1 & -> & HL1). rewrite (arm_TYPEDO_leave (cv_flush v) s c r _ Hlast HN).
        exists R1, M, pc6_leave. split; [exact Hms1|].
        cbn [arm_post]. split; [reflexivity|]. split; [| apply MFRAME_refl].
        split; [exact HM|]. split; [exact HX|]. split; [apply same_blocks_refl | exact HL1].
    - (* [comment removed for export] *)
      rewrite (arm_TYPEDO_last (cv_flush v) s c r Hlast).
      pose proof (szwrap32_of_mod32 (is_last s) Hlr) as Esz.
      assert (Hnz : szwrap 32 (is_last s mod 2 ^ 32) mod 2 ^ 64 <> 0).
      { rewrite Esz. apply mod64_nz; [exact Hlast | clear - Hlr; lia]. }
      arm_symexS ilS 12%nat [false] [RVal (EVar 45%nat)] (@nil (Z * expr)) [(45%nat, 2 ^ 32)] v r
        [is_last s mod 2 ^ 32] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x5ec))) M s6u_rom) R' HR' Hfr Hms.
      43: (symex_auto; try arm_side).
      42: (symex_auto; try arm_side).
      41: (symex_auto; try arm_side).
      40: (symex_auto; try arm_side).
      39: (symex_auto; try arm_side).
      38: (symex_auto; try arm_side).
      37: (symex_auto; try arm_side).
      36: (symex_auto; try arm_side).
      35: (symex_auto; try arm_side).
      34: (symex_auto; try arm_side).
      33: (symex_auto; try arm_side).
      32: (symex_auto; try arm_side).
      31: (symex_auto; try arm_side).
      30: (symex_auto; try arm_side).
      29: (symex_auto; try arm_side).
      28: (symex_auto; try arm_side).
      27: (symex_auto; try arm_side).
      26: (symex_auto; try arm_side).
      25: (symex_auto; try arm_side).
      24: (symex_auto; try arm_side).
      23: (symex_auto; try arm_side).
      22: (symex_auto; try arm_side).
      21: (symex_auto; try arm_side).
      20: (symex_auto; try arm_side).
      19: (symex_auto; try arm_side).
      18: (symex_auto; try arm_side).
      17: (symex_auto; try arm_side).
      16: (symex_auto; try arm_side).
      15: (symex_auto; try arm_side).
      14: (symex_auto; try arm_side).
      13: (symex_auto; try arm_side).
      12: (symex_auto; try arm_side).
      11: (symex_auto; try arm_side).
      10: (symex_auto; try arm_side).
      9: (symex_auto; try arm_side).
      8: (symex_auto; try arm_side).
      7: (symex_auto; try arm_side).
      6: (symex_auto; try arm_side).
      5: (symex_auto; try arm_side).
      4: (symex_auto; try arm_side).
      3: (symex_auto; try arm_side).
      2: (symex_auto; try arm_side).
      1: (symex_auto; try arm_side).
      set (r' := irset_bits (irset_hold r (Z.shiftr (ir_hold r) (Z.land (ir_bits r) 7))) (wrap32 (ir_bits r - Z.land (ir_bits r) 7))).
      set (M1 := wbytes M (zw (cv_S v + 8)) (Z_to_le_bytes 4 16206)).
      assert (Hput : 0 <= ir_put r <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
      assert (E7 : Z.land (ir_bits r) 7 = ir_bits r mod 8) by apply land7_mod.
      assert (Hm8 : 0 <= ir_bits r mod 8 < 8) by (apply Z.mod_pos_bound; lia).
      assert (Hml : ir_bits r mod 8 <= ir_bits r) by (apply Z.mod_le; clear - Rbits; lia).
      assert (Ebits : wrap32 (ir_bits r - Z.land (ir_bits r) 7) = Z.land (ir_bits r) (-8)).
      { rewrite land_m8 by (clear - Rbits; lia). apply wrap32_id. rewrite E7. clear - Rbits Hm8 Hml. lia. }
      assert (HM0 : LMEM v (mkW s c r') M) by (apply (LMEM_regs v s c r c r' M HM); reflexivity).
      assert (HM1 : LMEM v (mkW (iset_mode s CHECK) c r') M1).
      { apply (LMEM_store_scalar v C s c r' _ M 8 _ HM0); [clear; lia | cbn; clear; lia | exact Hput | | st_eq | st_eq | st_eq | st_eq].
        apply (is6_upd_mode_h M (cv_S v) _ s CHECK Msc); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
      arm_disp C HM1 Hfr R2 Hms2 G26' Hfr2.
      exists R2, M1, (arm6_pc (is_mode (iset_mode s CHECK))). split; [eapply msteps_trans; [| exact Hms2]; subst M1; by_run Hms|].
      cbn [arm_post]. split; [reflexivity|]. split; [| split; [split; [reflexivity | split; reflexivity] |]].
      + split; [exact HM1|]. split; [subst M1; retc_tower C HRC|]. split.
        * apply (LX_step0 v s c r _ c r' HX NH NB); subst r'; try reflexivity; [live_mode_tac | exact Xret | exact Xmsg | bk_side].
        * symex_reg HR' (25%bv : reg) as G22'. symex_reg HR' (19%bv : reg) as G18'.
          unfold LREG_arm, LVARS; cbn [w_r]. subst r'. cbn [ir_have ir_put ir_left ir_hold ir_bits ir_out ir_next irset_bits irset_hold].
          split; [lfix_close2 Hfr2 Hfr HR'|]. split; [| intros _; exact G26'].
          regs_via2 Hfr2 Hfr.
          -- rewrite G22'. change (2 ^ 3) with 8. rewrite zalu_srl_small by (clear - Rhold64 Hm8; lia). rewrite shiftr_div by (clear - Hm8 E7; lia).
             rewrite E7. reflexivity.
          -- rewrite G18', Ebits. reflexivity.
      + subst M1.
        apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r) M M); [apply MFRAME_refl | lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
  Qed.

  Theorem arm_TYPEDO_sim : arm_stmt TYPEDO.
  Proof.
    intros v w R M C Hmode HE HP. destruct w as [s c r]. cbn [w_s] in Hmode.
    rewrite dispatch_eq. cbn [w_s]. rewrite Hmode. change (arm_for ivar_16 (cv_flush v) TYPEDO) with (arm_TYPEDO ivar_16 (cv_flush v)).
    exact (typedo_core v s c r R M C (or_intror Hmode) HE HP).
  Qed.

  (* [comment removed for export] *)
  Theorem arm_TYPE_sim : arm_stmt TYPE.
  Proof.
    intros v w R M C Hmode HE HP. destruct w as [s c r]. cbn [w_s] in Hmode.
    rewrite dispatch_eq. cbn [w_s]. rewrite Hmode. change (arm_for ivar_16 (cv_flush v) TYPE) with (arm_TYPE ivar_16 (cv_flush v)).
    unfold arm_TYPE. cbn [iv_flush_exits ivar_16 andb].
    pose proof HE as HE0. destruct HE as (HM & HRC & HX & (HF & HV & G26)).
    arm_begin C HM HRC HX HF HV HP.
    destruct (Z_lt_le_dec (cv_flush v) 5) as [Fl4|Fl5].
    2:{ (* E8c (      ): Z_BLOCK / Z_TREES: TYPE leaves (+ 0x5dc -> + 0x2564 -> the leave) *)
      replace ((cv_flush v =? Z_BLOCK) || (cv_flush v =? Z_TREES)) with true
        by (symmetry; apply orb_true_iff; unfold Z_BLOCK, Z_TREES; destruct (Z.eq_dec (cv_flush v) 5) as [E|E];
            [left; apply Z.eqb_eq; exact E | right; apply Z.eqb_eq; clear - Cflush Fl5 E; lia]).
      assert (Ef5 : (cv_flush v - 5) mod 2 ^ 64 = cv_flush v - 5) by (apply Z.mod_small; clear - Cflush Fl5; lia).
      arm_symexS ilS 8%nat [false] [RVal (EVar 45%nat); RVal (EVar 46%nat)] (@nil (Z * expr)) [(45%nat, 2 ^ 64); (46%nat, 2 ^ 64)] v r
        [(cv_flush v - 5) mod 2 ^ 64; ir_ret r mod 2 ^ 64] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x5dc))) M s6u_rom) R' HR' Hfr Hms.
      45: (symex_auto; try arm_side).
      44: (symex_auto; try arm_side).
      43: (symex_auto; try arm_side).
      42: (symex_auto; try arm_side).
      41: (symex_auto; try arm_side).
      40: (symex_auto; try arm_side).
      39: (symex_auto; try arm_side).
      38: (symex_auto; try arm_side).
      37: (symex_auto; try arm_side).
      36: (symex_auto; try arm_side).
      35: (symex_auto; try arm_side).
      34: (symex_auto; try arm_side).
      33: (symex_auto; try arm_side).
      32: (symex_auto; try arm_side).
      31: (symex_auto; try arm_side).
      30: (symex_auto; try arm_side).
      29: (symex_auto; try arm_side).
      28: (symex_auto; try arm_side).
      27: (symex_auto; try arm_side).
      26: (symex_auto; try arm_side).
      25: (symex_auto; try arm_side).
      24: (symex_auto; try arm_side).
      23: (symex_auto; try arm_side).
      22: (symex_auto; try arm_side).
      21: (symex_auto; try arm_side).
      20: (symex_auto; try arm_side).
      19: (symex_auto; try arm_side).
      18: (symex_auto; try arm_side).
      17: (symex_auto; try arm_side).
      16: (symex_auto; try arm_side).
      15: (symex_auto; try arm_side).
      14: (symex_auto; try arm_side).
      13: (symex_auto; try arm_side).
      12: (symex_auto; try arm_side).
      11: (symex_auto; try arm_side).
      10: (symex_auto; try arm_side).
      9: (symex_auto; try arm_side).
      8: (symex_auto; try arm_side).
      7: (symex_auto; try arm_side).
      6: (symex_auto; try arm_side).
      5: (symex_auto; try arm_side).
      4: (symex_auto; try arm_side).
      3: (symex_auto; try arm_side).
      2: (symex_auto; try arm_side).
      1: (symex_auto; try arm_side).
      all: match goal with |- exists _ _ _, _ => idtac | |- ?G => idtac "TYPE LEAVE LEFT" G end.
      exists R', M, pc6_leave. split; [by_run Hms|].
      cbn [arm_post aleave]. split; [reflexivity|]. split; [| apply MFRAME_refl].
      split; [exact HM|]. split; [exact HX|]. split; [apply same_blocks_refl|].
      symex_reg HR' (27%bv : reg) as G26'.
      unfold LREG_leave, LVARS, INF_FRAME; cbn [w_r].
      repeat match goal with |- _ /\ _ => split end;
        try (lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end).
      rewrite G26'. apply zw_neg_mod. }
    replace ((cv_flush v =? Z_BLOCK) || (cv_flush v =? Z_TREES)) with false
      by (symmetry; apply orb_false_intro; apply Z.eqb_neq; unfold Z_BLOCK, Z_TREES; clear - Fl4; lia).
    assert (Ef5 : (cv_flush v - 5) mod 2 ^ 64 = cv_flush v - 5 + 2 ^ 64) by (apply zmod64_neg; clear - Cflush Fl4; lia).
    arm_symex ilS 6%nat [true] [RVal (EVar 45%nat)] (@nil (Z * expr)) [(45%nat, 2 ^ 64)] v r
      [(cv_flush v - 5) mod 2 ^ 64] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x5dc))) M s6u_rom) R1 HR1 Hfr Hms1.
    all: try arm_side.
    assert (HE1 : ENTRY v (mkW s c r) R1 M).
    { split; [exact HM|]. split; [exact HRC|]. split; [exact HX|].
      unfold LREG_arm, LVARS; cbn [w_r]. split; [apply (LFIX_frame v R R1 _ HF Hfr); reflexivity|].
      split; [regs_via Hfr | intros Hb; rewrite (Hfr (27%bv : reg) eq_refl); exact (G26 Hb)]. }
    destruct (typedo_core v s c r R1 M C (or_introl Hmode) HE1 HP) as (R' & M' & pc' & Hms2 & HPOST).
    exists R', M', pc'. split; [| exact HPOST].
    eapply msteps_trans; [| exact Hms2]. by_run Hms1.
  Qed.
End ArmTYPE2.
End FXG.
