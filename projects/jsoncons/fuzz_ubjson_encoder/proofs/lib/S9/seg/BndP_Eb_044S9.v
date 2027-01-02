(* Machine-generated data computed from the task's compiled program image (decoder-built tables and encoded data blocks); may contain fragments of third-party object code - see NOTICE. No Anthropic licence header applies to this file. *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* [comment removed for export] *)
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib Require S8.SegCodec.  Import SegCodec.StrNota.
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib Require BvWfKernel.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.jsoncons.fuzz_ubjson_encoder.images Require Import AsanUbsan.
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib Require Import S8.PropExec S8.AxSymExec3 S8.AxSymExec3B S8.AxSymExec3Sound S8.AsanPlanCore S8.LibSym S8.SegRun S8.SegPlan S8.SegPlanAuto S8.SegPlanJoin S9.Eb0PlanKit S9.Eb0PlanKitIt.
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib Require S8.SegPlanFast.
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib.S9.seg Require BndT_Eb_000S9.

Module LibSegEb_brvQ.
Import ListNotations. Import AX2. Import AX2B.
Open Scope Z_scope.
Unset Lia Cache.
Abbreviation RSEGS := AsanUbsan.M.loaded_segments.
Definition ITR : list (Z * nat) := BndT_Eb_000S9.SegItab_Eb_2120cf.ITR.
Definition IT : itab := BndT_Eb_000S9.SegItab_Eb_2120cf.IT.
Definition ENDS : list Z := [510648].
Definition STOPS1 : list Z := [510648] ++ ENDS.
Definition NX0 : nat := 72.
Definition v0 (k : Z) : expr := EAlu Instr.ALU_ADD (EVar 0) (ELit k).
Definition L : expr := EVar 4.
Definition regs0 : list expr := Eval vm_compute in (SegCodec.run (SegCodec.lst SegCodec.sc_E) ",20#$1+$2-80$3$4$5$6$7$2+$2-80$:$;$<$=$>$?$10$11+&6$2?#3#7???8000$2?$24$26$25$17$18$19$2?#7???8000$1<$1=$1>$1?"%pstring).
Definition kn0 : list kentry := Eval vm_compute in (SegCodec.run (SegCodec.lst SegCodec.sc_kentry) ",29%#10000#13?000!##1460?8,8#7???8000!##146100,4#1'$2#7???7?801080#800000000000&$2#20($2-80#80'$24#69<000#7????????>80&$24#8)##7???7000#100000001000$24##180#&6$24#3#7???8000#3#&6+$24#20#3#7???8000#2<#&6+$24#14#3#7???8000#1($24##180)$2-80#80$24##180'$26#69<000#7??????????0&$26#8)##7???7000#100000001000$26##10#&6$26#3#7???8000#2($26##10)$2-80#80$26##10)$24##180$26##10'$2?#69<000#7????????>00&$2?#20,$2?##200($2?##200)##7???7000#100000001000$2?##200(&6$2?#3#7???8000#40!$2?#1?8,8$30'$30#1000#7???????????($30##1)##7???7000#100000001000$30##1)$2?##200$30##1)$2-80#80$2?##200)$2-80#80$30##1)$24##180$2?##200)$24##180$30##1)&6$24#3#7???8000#30&6$2?#3#7???8000#40)$26##10$2?##200)$26##10$30##1)&6$26#3#7???8000#2&6$2?#3#7???8000#40)$2?##200##10000#12?000"%pstring).
Definition ss0 : sym_state := SS 753496 regs0 [] kn0 NX0.
Definition F0 : list SGP.region := [((EVar 47), (0), ELit 8)].
Definition F0L : list SR.region := [((EVar 47), (0), 8)].
Definition BF : nat := 1000.

Definition BR : list SGP.bfact := [].

Definition XSTEP := SGP.xstep_none.
Definition XSTEP2 := SGP.xstep2_none.
Definition AUTO := SGA.auto RSEGS IT X_CPY X_SET X_LEN RO_LO RO_HI BF STOPS1 ENDS A0 F0.
Definition LOADB := SGP.loadbyte IT BR.
Definition BLOCK := SGP.step1 RSEGS IT X_CPY X_SET X_LEN RO_LO RO_HI BF F0 (SR.SBlock STOPS1).
Set Printing Width 1000000. Set Printing Depth 1000000.

Definition ex1 : list SGA.aitem * (Z * sym_state) := Eval vm_compute in (SegCodec.run (SegCodec.sc_pair (SegCodec.lst SegCodec.sc_aitem) (SegCodec.sc_pair SegCodec.sc_Z SegCodec.sc_sstate)) ",1!!,2#7<:;8#7<:;8#5=#7<:;8,20##;7?74+$2-80$3$4$5$6$7$2+$2-80+&6$2?#3#7???8000#40$<$=$>$?$10$11+&6$2?#3#7???8000$2?$24$26$25$17$18$19$2?#7???8000$1<$1=$1>$1?,,2:!$2?#,8#45>0360>%#10000#13?000!##1460?8,8#7???8000!##146100,4#1'$2#7???7?801080#800000000000&$2#20($2-80#80'$24#69<000#7????????>80&$24#8)##7???7000#100000001000$24##180#&6$24#3#7???8000#3#&6+$24#20#3#7???8000#2<#&6+$24#14#3#7???8000#1($24##180)$2-80#80$24##180'$26#69<000#7??????????0&$26#8)##7???7000#100000001000$26##10#&6$26#3#7???8000#2($26##10)$2-80#80$26##10)$24##180$26##10'$2?#69<000#7????????>00&$2?#20,$2?#8#1?8($2?##200)##7???7000#100000001000$2?##200(&6$2?#3#7???8000#40!$2?#1?8,8$30'$30#1000#7???????????($30##1)##7???7000#100000001000$30##1)$2?##200$30##1)$2-80#80$2?##200)$2-80#80$30##1)$24##180$2?##200)$24##180$30##1)&6$24#3#7???8000#30&6$2?#3#7???8000#40)$26##10$2?##200)$26##10$30##1)&6$26#3#7???8000#2&6$2?#3#7???8000#40)$2?##200##10000#12?000,48!"%pstring).
Definition s1 : sym_state := snd (snd ex1).

Definition plan : SGP.splan := SGA.mkplan (fst ex1) (SGP.PEnd 0).
Definition in_foot (b : expr) (k : Z) (w : Z) : bool :=
  existsb (fun r : SR.region => let '(rb, rlo, rlen) := r in (expr_eqb rb b && Z.leb rlo k && Z.leb (k + w) (rlo + rlen))%bool) F0L.
Definition in_kn0 (K : kentry) : bool := existsb (APC.kentry_eqb K) kn0.
Definition SPV : nat := 0%nat.
Definition live (spoff : Z) (b : expr) (k : Z) : bool := (negb (expr_eqb b (EVar SPV)) || Z.leb spoff k)%bool.

Definition cells_of (sF : sym_state) (spoff : Z) : list kentry :=
  List.filter (fun K => match K with
     | KWord (SA b k) w _ => live spoff b k && (in_foot b k (Z.of_nat w) || negb (in_kn0 K))
     | KZero (SA b k) (ELit n) | KFill (SA b k) (ELit n) _ | KBlob (SA b k) (ELit n) _ => live spoff b k && (in_foot b k n || negb (in_kn0 K))
     | KZero (SA b k) _ | KFill (SA b k) _ _ | KBlob (SA b k) _ _ => live spoff b k && (in_foot b k 1 || negb (in_kn0 K))
     | KUnk (SA b k) (ELit n) => live spoff b k && (in_foot b k n || negb (in_kn0 K))
     | KRange _ _ _ | KAlign _ _ => negb (in_kn0 K)
     | _ => false end)%bool (s_know sF).
Definition spoff_of (sF : sym_state) : Z := match nth 2 (s_regs sF) (ELit 0) with EAlu _ (EVar v) (ELit k) => if Nat.eqb v SPV then k else 0 | _ => 0 end.

Definition regs_out0 : list expr := Eval vm_compute in (s_regs s1).
Definition exit_sp_off0 : Z := Eval vm_compute in (spoff_of s1).
Definition cells0 : list kentry := Eval vm_compute in (cells_of s1 exit_sp_off0).
Definition nfresh0 : nat := Eval vm_compute in (s_next s1 - NX0)%nat.
Definition exit_pc0 : Z := Eval vm_compute in (s_pc s1).
Definition ps0 : SR.post_spec := SR.PS 510648 (map (fun i => (i, nth i regs_out0 (ELit 0))) (seq 1 31)) F0L cells0.

Definition SXALL : list sym_state := [].
Definition mkps (st : sym_state) : SR.post_spec :=
  SR.PS (s_pc st) (map (fun i => (i, nth i (s_regs st) (ELit 0))) (seq 1 31)) F0L (cells_of st (spoff_of st)).
Definition PSS : list SR.post_spec := [ps0] ++ map mkps SXALL.
Definition ps := ps0. Definition regs_out := regs_out0. Definition cells := cells0. Definition nfresh := nfresh0.

Lemma cert : SGP.cert_ok RSEGS BndT_Eb_000S9.SegItab_Eb_2120cf.IT X_CPY X_SET X_LEN RO_LO RO_HI BF A0 NX0 BR XSTEP SGP.xstep2_none F0 PSS plan 753496 regs0 kn0 = true.
Proof. apply SegPlanFast.SGF.cert_of_fast. vm_cast_no_check (@eq_refl bool true). Qed.

Definition seg_sound_ax := as0_plan_sound_it BndT_Eb_000S9.SegItab_Eb_2120cf.IT BndT_Eb_000S9.SegItab_Eb_2120cf.IT_sound BF NX0 BR XSTEP F0 PSS plan 753496 regs0 kn0 cert (SGP.xstep_none_ok RSEGS NX0 BR F0).
End LibSegEb_brvQ.

Module LibSegEb_brvR2.
Import ListNotations. Import AX2. Import AX2B.
Open Scope Z_scope.
Unset Lia Cache.
Abbreviation RSEGS := AsanUbsan.M.loaded_segments.
Definition ITR : list (Z * nat) := BndT_Eb_000S9.SegItab_Eb_2120cf.ITR.
Definition IT : itab := BndT_Eb_000S9.SegItab_Eb_2120cf.IT.
Definition ENDS : list Z := [753756].
Definition STOPS1 : list Z := [753756] ++ ENDS.
Definition NX0 : nat := 72.
Definition v0 (k : Z) : expr := EAlu Instr.ALU_ADD (EVar 0) (ELit k).
Definition L : expr := EVar 4.
Definition regs0 : list expr := Eval vm_compute in (SegCodec.run (SegCodec.lst SegCodec.sc_E) ",20#$1+$2-80$3$4$5$6$7$2+$2-80$:$;$<$=$>$?$10$11+&6$2?#3#7???8000$2?$24$26$25$17$18$19$2?#7???8000$1<$1=$1>$1?"%pstring).
Definition kn0 : list kentry := Eval vm_compute in (SegCodec.run (SegCodec.lst SegCodec.sc_kentry) ",36%#10000#13?000!##1460?8,8#7???8000!##146100,4#1'$2#7???7?801080#800000000000&$2#20($2-80#80'$24#69<000#7????????>80&$24#8)##7???7000#100000001000$24##180#&6$24#3#7???8000#3#&6+$24#20#3#7???8000#2<#&6+$24#14#3#7???8000#1($24##180)$2-80#80$24##180'$26#69<000#7??????????0&$26#8)##7???7000#100000001000$26##10#&6$26#3#7???8000#2($26##10)$2-80#80$26##10)$24##180$26##10'$2?#69<000#7????????>00&$2?#20,$2?##200($2?##200)##7???7000#100000001000$2?##200(&6$2?#3#7???8000#40!$2?#1?8,8$30'$30#1000#7???????????($30##1)##7???7000#100000001000$30##1)$2?##200$30##1)$2-80#80$2?##200)$2-80#80$30##1)$24##180$2?##200)$24##180$30##1)&6$24#3#7???8000#30&6$2?#3#7???8000#40)$26##10$2?##200)$26##10$30##1)&6$26#3#7???8000#2&6$2?#3#7???8000#40)$2?##200##10000#12?000!$2-8,8$39!$2-10,8$3:!$2-18,8$3;!$2-20,8$3<!$2-28,8$3=!$2-30,8$3>!$2-38,8$3?!$2-40,8$40!$2-48,8$41!$2-50,8$42!$2-58,8$43!$2-60,8$44!$2-68,8$45"%pstring).
Definition ss0 : sym_state := SS 753524 regs0 [] kn0 NX0.
Definition F0 : list SGP.region := [((EVar 48), (0), ELit 1)].
Definition F0L : list SR.region := [((EVar 48), (0), 1)].
Definition BF : nat := 1000.

Definition BR : list SGP.bfact := [].

Definition XSTEP := SGP.xstep_none.
Definition XSTEP2 := SGP.xstep2_none.
Definition AUTO := SGA.auto RSEGS IT X_CPY X_SET X_LEN RO_LO RO_HI BF STOPS1 ENDS A0 F0.
Definition LOADB := SGP.loadbyte IT BR.
Definition BLOCK := SGP.step1 RSEGS IT X_CPY X_SET X_LEN RO_LO RO_HI BF F0 (SR.SBlock STOPS1).
Set Printing Width 1000000. Set Printing Depth 1000000.

Definition ex1 : list SGA.aitem * (Z * sym_state) := Eval vm_compute in (SegCodec.run (SegCodec.sc_pair (SegCodec.lst SegCodec.sc_aitem) (SegCodec.sc_pair SegCodec.sc_Z SegCodec.sc_sstate)) ",1!!,2#;805<#;805<#5=#;805<,20#$39$2$3$4$5$6$7$3:$3;$30$;$<$=$>$?$10$11$3<$3=$3>$3?$40$41$42$43$44$45$1<$1=$1>$1?,,34!$30#,1#'$2#7???7?801080#800000000000&$2#20($2-80#80'$24#69<000#7????????>80&$24#8)##7???7000#100000001000$24##180#&6$24#3#7???8000#3#&6+$24#20#3#7???8000#2<#&6+$24#14#3#7???8000#1($24##180)$2-80#80$24##180'$26#69<000#7??????????0&$26#8)##7???7000#100000001000$26##10#&6$26#3#7???8000#2($26##10)$2-80#80$26##10)$24##180$26##10'$2?#69<000#7????????>00&$2?#20,$2?##200($2?##200)##7???7000#100000001000$2?##200(&6$2?#3#7???8000#40!$2?#1?8,8$30'$30#1000#7???????????($30##1)##7???7000#100000001000$30##1)$2?##200$30##1)$2-80#80$2?##200)$2-80#80$30##1)$24##180$2?##200)$24##180$30##1)&6$24#3#7???8000#30&6$2?#3#7???8000#40)$26##10$2?##200)$26##10$30##1)&6$26#3#7???8000#2&6$2?#3#7???8000#40)$2?##200##10000#12?000!$2-8,8$39!$2-10,8$3:!$2-18,8$3;!$2-20,8$3<!$2-28,8$3=!$2-30,8$3>!$2-38,8$3?!$2-40,8$40!$2-48,8$41!$2-50,8$42!$2-58,8$43!$2-60,8$44!$2-68,8$45,48!"%pstring).
Definition s1 : sym_state := snd (snd ex1).

Definition plan : SGP.splan := SGA.mkplan (fst ex1) (SGP.PEnd 0).
Definition in_foot (b : expr) (k : Z) (w : Z) : bool :=
  existsb (fun r : SR.region => let '(rb, rlo, rlen) := r in (expr_eqb rb b && Z.leb rlo k && Z.leb (k + w) (rlo + rlen))%bool) F0L.
Definition in_kn0 (K : kentry) : bool := existsb (APC.kentry_eqb K) kn0.
Definition SPV : nat := 0%nat.
Definition live (spoff : Z) (b : expr) (k : Z) : bool := (negb (expr_eqb b (EVar SPV)) || Z.leb spoff k)%bool.

Definition cells_of (sF : sym_state) (spoff : Z) : list kentry :=
  List.filter (fun K => match K with
     | KWord (SA b k) w _ => live spoff b k && (in_foot b k (Z.of_nat w) || negb (in_kn0 K))
     | KZero (SA b k) (ELit n) | KFill (SA b k) (ELit n) _ | KBlob (SA b k) (ELit n) _ => live spoff b k && (in_foot b k n || negb (in_kn0 K))
     | KZero (SA b k) _ | KFill (SA b k) _ _ | KBlob (SA b k) _ _ => live spoff b k && (in_foot b k 1 || negb (in_kn0 K))
     | KUnk (SA b k) (ELit n) => live spoff b k && (in_foot b k n || negb (in_kn0 K))
     | KRange _ _ _ | KAlign _ _ => negb (in_kn0 K)
     | _ => false end)%bool (s_know sF).
Definition spoff_of (sF : sym_state) : Z := match nth 2 (s_regs sF) (ELit 0) with EAlu _ (EVar v) (ELit k) => if Nat.eqb v SPV then k else 0 | _ => 0 end.

Definition regs_out0 : list expr := Eval vm_compute in (s_regs s1).
Definition exit_sp_off0 : Z := Eval vm_compute in (spoff_of s1).
Definition cells0 : list kentry := Eval vm_compute in (cells_of s1 exit_sp_off0).
Definition nfresh0 : nat := Eval vm_compute in (s_next s1 - NX0)%nat.
Definition exit_pc0 : Z := Eval vm_compute in (s_pc s1).
Definition ps0 : SR.post_spec := SR.PS 753756 (map (fun i => (i, nth i regs_out0 (ELit 0))) (seq 1 31)) F0L cells0.

Definition SXALL : list sym_state := [].
Definition mkps (st : sym_state) : SR.post_spec :=
  SR.PS (s_pc st) (map (fun i => (i, nth i (s_regs st) (ELit 0))) (seq 1 31)) F0L (cells_of st (spoff_of st)).
Definition PSS : list SR.post_spec := [ps0] ++ map mkps SXALL.
Definition ps := ps0. Definition regs_out := regs_out0. Definition cells := cells0. Definition nfresh := nfresh0.

Lemma cert : SGP.cert_ok RSEGS BndT_Eb_000S9.SegItab_Eb_2120cf.IT X_CPY X_SET X_LEN RO_LO RO_HI BF A0 NX0 BR XSTEP SGP.xstep2_none F0 PSS plan 753524 regs0 kn0 = true.
Proof. apply SegPlanFast.SGF.cert_of_fast. vm_cast_no_check (@eq_refl bool true). Qed.

Definition seg_sound_ax := as0_plan_sound_it BndT_Eb_000S9.SegItab_Eb_2120cf.IT BndT_Eb_000S9.SegItab_Eb_2120cf.IT_sound BF NX0 BR XSTEP F0 PSS plan 753524 regs0 kn0 cert (SGP.xstep_none_ok RSEGS NX0 BR F0).
End LibSegEb_brvR2.

Module LibSegEb_brvRD.
Import ListNotations. Import AX2. Import AX2B.
Open Scope Z_scope.
Unset Lia Cache.
Abbreviation RSEGS := AsanUbsan.M.loaded_segments.
Definition ITR : list (Z * nat) := BndT_Eb_000S9.SegItab_Eb_2120cf.ITR.
Definition IT : itab := BndT_Eb_000S9.SegItab_Eb_2120cf.IT.
Definition ENDS : list Z := [752736; 720296].
Definition STOPS1 : list Z := [752736; 720296] ++ ENDS.
Definition NX0 : nat := 72.
Definition v0 (k : Z) : expr := EAlu Instr.ALU_ADD (EVar 0) (ELit k).
Definition L : expr := EVar 4.
Definition regs0 : list expr := Eval vm_compute in (SegCodec.run (SegCodec.lst SegCodec.sc_E) ",20#$1+$2-80$3$4$5$6$7$2+$2-80$23$;$<$=$>$?$10$11+&6$2?#3#7???8000$2?$24$26$25+$2?#90#8$19$2?#7???8000$1<$1=$1>$1?"%pstring).
Definition kn0 : list kentry := Eval vm_compute in (SegCodec.run (SegCodec.lst SegCodec.sc_kentry) ",38%#10000#13?000!##1460?8,8#7???8000!##146100,4#1'$2#7???7?801080#800000000000&$2#20($2-80#80'$24#69<000#7????????>80&$24#8)##7???7000#100000001000$24##180#&6$24#3#7???8000#3#&6+$24#20#3#7???8000#2<#&6+$24#14#3#7???8000#1($24##180)$2-80#80$24##180'$26#69<000#7??????????0&$26#8)##7???7000#100000001000$26##10#&6$26#3#7???8000#2($26##10)$2-80#80$26##10)$24##180$26##10'$2?#69<000#7????????>00&$2?#20,$2?##200($2?##200)##7???7000#100000001000$2?##200(&6$2?#3#7???8000#40!$2?#1?8,8$30'$30#1000#7???????????($30##1)##7???7000#100000001000$30##1)$2?##200$30##1)$2-80#80$2?##200)$2-80#80$30##1)$24##180$2?##200)$24##180$30##1)&6$24#3#7???8000#30&6$2?#3#7???8000#40)$26##10$2?##200)$26##10$30##1)&6$26#3#7???8000#2&6$2?#3#7???8000#40)$2?##200##10000#12?000'$25#69<000#7??????????8&$25#8)##7???7000#100000001000$25##8#&6$25#3#7???8000#1($25##8)$2-80#80$25##8!$25#,8#137=80###8001>?;0#10)$24##180$25##8)$26##10$25##8)$2?##200$25##8)$30##1$25##8)&6$2?#3#7???8000#40&6$25#3#7???8000#1)&6$2?#3#7???8000#40##8001>?;0#10'$23##8"%pstring).
Definition ss0 : sym_state := SS 752584 regs0 [] kn0 NX0.
Definition F0 : list SGP.region := [].
Definition F0L : list SR.region := [].
Definition BF : nat := 1000.

Definition BR : list SGP.bfact := [].

Definition XSTEP := SGP.xstep_none.
Definition XSTEP2 := SGP.xstep2_none.
Definition AUTO := SGA.auto RSEGS IT X_CPY X_SET X_LEN RO_LO RO_HI BF STOPS1 ENDS A0 F0.
Definition LOADB := SGP.loadbyte IT BR.
Definition BLOCK := SGP.step1 RSEGS IT X_CPY X_SET X_LEN RO_LO RO_HI BF F0 (SR.SBlock STOPS1).
Set Printing Width 1000000. Set Printing Depth 1000000.

Definition ex1 : list SGA.aitem * (Z * sym_state) := Eval vm_compute in (SegCodec.run (SegCodec.sc_pair (SegCodec.lst SegCodec.sc_aitem) (SegCodec.sc_pair SegCodec.sc_Z SegCodec.sc_sstate)) ",#5;#;7;<8,20#$1+$2-80$3$4$5$6$7$2+$2-80$23$;$<$=$>$?$10$11+&6$2?#3#7???8000$2?$24$26$25+$2?#90#8$19$2?#7???8000$1<$1=$1>$1?,,38%#10000#13?000!##1460?8,8#7???8000!##146100,4#1'$2#7???7?801080#800000000000&$2#20($2-80#80'$24#69<000#7????????>80&$24#8)##7???7000#100000001000$24##180#&6$24#3#7???8000#3#&6+$24#20#3#7???8000#2<#&6+$24#14#3#7???8000#1($24##180)$2-80#80$24##180'$26#69<000#7??????????0&$26#8)##7???7000#100000001000$26##10#&6$26#3#7???8000#2($26##10)$2-80#80$26##10)$24##180$26##10'$2?#69<000#7????????>00&$2?#20,$2?##200($2?##200)##7???7000#100000001000$2?##200(&6$2?#3#7???8000#40!$2?#1?8,8$30'$30#1000#7???????????($30##1)##7???7000#100000001000$30##1)$2?##200$30##1)$2-80#80$2?##200)$2-80#80$30##1)$24##180$2?##200)$24##180$30##1)&6$24#3#7???8000#30&6$2?#3#7???8000#40)$26##10$2?##200)$26##10$30##1)&6$26#3#7???8000#2&6$2?#3#7???8000#40)$2?##200##10000#12?000'$25#69<000#7??????????8&$25#8)##7???7000#100000001000$25##8#&6$25#3#7???8000#1($25##8)$2-80#80$25##8!$25#,8#137=80###8001>?;0#10)$24##180$25##8)$26##10$25##8)$2?##200$25##8)$30##1$25##8)&6$2?#3#7???8000#40&6$25#3#7???8000#1)&6$2?#3#7???8000#40##8001>?;0#10'$23##8,48!"%pstring).
Definition s1 : sym_state := snd (snd ex1).

Definition arms2 := Eval vm_compute in (match SGP.branch_probe IT s1 with Some e => SGP.case_arms s1 e 0 | None => None end).
Definition f2 : sym_state := match arms2 with Some (Some s, _) => s | _ => s1 end.
Definition t2 : sym_state := match arms2 with Some (_, Some s) => s | _ => s1 end.

Definition ex3 : list SGA.aitem * (Z * sym_state) := Eval vm_compute in (SegCodec.run (SegCodec.sc_pair (SegCodec.lst SegCodec.sc_aitem) (SegCodec.sc_pair SegCodec.sc_Z SegCodec.sc_sstate)) ",1!!,4#;7<60#:?=:8#;7<60#:?=:8#5=#;7<60,20#$1+$2-80$3$4$5$6$7$2+$2-80#137=;0&8&8+@#100000000000000$48@#10000000000&9$48#??00&8@#1000000&9$48#??0000@#100000000%6$48#18&8+&9&6$48#18#??0000@#1000000%6&6$48#8#18&8&9&6$48#28#??00&6$48#38&9&6$48#18#??0000&8+@#100000000000000$48@#10000000000&9$48#??00&8@#1000000&9$48#??0000@#100000000%6$48#18#:<808&8&9&6$48#28#??00&6$48#38&9&6$48#28#??00$11+&6$2?#3#7???8000$2?$24$26$25+$2?#90#8$19$2?#7???8000$1<$1=$1>$1?,,39'&4&1$23#8#1#1#1%#10000#13?000!##1460?8,8#7???8000!##146100,4#1'$2#7???7?801080#800000000000&$2#20($2-80#80'$24#69<000#7????????>80&$24#8)##7???7000#100000001000$24##180#&6$24#3#7???8000#3#&6+$24#20#3#7???8000#2<#&6+$24#14#3#7???8000#1($24##180)$2-80#80$24##180'$26#69<000#7??????????0&$26#8)##7???7000#100000001000$26##10#&6$26#3#7???8000#2($26##10)$2-80#80$26##10)$24##180$26##10'$2?#69<000#7????????>00&$2?#20,$2?##200($2?##200)##7???7000#100000001000$2?##200(&6$2?#3#7???8000#40!$2?#1?8,8$30'$30#1000#7???????????($30##1)##7???7000#100000001000$30##1)$2?##200$30##1)$2-80#80$2?##200)$2-80#80$30##1)$24##180$2?##200)$24##180$30##1)&6$24#3#7???8000#30&6$2?#3#7???8000#40)$26##10$2?##200)$26##10$30##1)&6$26#3#7???8000#2&6$2?#3#7???8000#40)$2?##200##10000#12?000'$25#69<000#7??????????8&$25#8)##7???7000#100000001000$25##8#&6$25#3#7???8000#1($25##8)$2-80#80$25##8!$25#,8#137=80###8001>?;0#10)$24##180$25##8)$26##10$25##8)$2?##200$25##8)$30##1$25##8)&6$2?#3#7???8000#40&6$25#3#7???8000#1)&6$2?#3#7???8000#40##8001>?;0#10'$23##8,49!"%pstring).
Definition s3 : sym_state := snd (snd ex3).

Definition ex4 : list SGA.aitem * (Z * sym_state) := Eval vm_compute in (SegCodec.run (SegCodec.sc_pair (SegCodec.lst SegCodec.sc_aitem) (SegCodec.sc_pair SegCodec.sc_Z SegCodec.sc_sstate)) ",1!!,4#;7<60#:?=:8#;7<60#:?=:8#5=#:?=:8,20##;80<<+$2-80$3$4$5$6$7$2+$2-80$26#1$<$=$>$?$10$11+&6$2?#3#7???8000$2?$24$26$25+$2?#90#8$19$2?#7???8000$1<$1=$1>$1?,,39'&4&1$23#8#1##%#10000#13?000!##1460?8,8#7???8000!##146100,4#1'$2#7???7?801080#800000000000&$2#20($2-80#80'$24#69<000#7????????>80&$24#8)##7???7000#100000001000$24##180#&6$24#3#7???8000#3#&6+$24#20#3#7???8000#2<#&6+$24#14#3#7???8000#1($24##180)$2-80#80$24##180'$26#69<000#7??????????0&$26#8)##7???7000#100000001000$26##10#&6$26#3#7???8000#2($26##10)$2-80#80$26##10)$24##180$26##10'$2?#69<000#7????????>00&$2?#20,$2?##200($2?##200)##7???7000#100000001000$2?##200(&6$2?#3#7???8000#40!$2?#1?8,8$30'$30#1000#7???????????($30##1)##7???7000#100000001000$30##1)$2?##200$30##1)$2-80#80$2?##200)$2-80#80$30##1)$24##180$2?##200)$24##180$30##1)&6$24#3#7???8000#30&6$2?#3#7???8000#40)$26##10$2?##200)$26##10$30##1)&6$26#3#7???8000#2&6$2?#3#7???8000#40)$2?##200##10000#12?000'$25#69<000#7??????????8&$25#8)##7???7000#100000001000$25##8#&6$25#3#7???8000#1($25##8)$2-80#80$25##8!$25#,8#137=80###8001>?;0#10)$24##180$25##8)$26##10$25##8)$2?##200$25##8)$30##1$25##8)&6$2?#3#7???8000#40&6$25#3#7???8000#1)&6$2?#3#7???8000#40##8001>?;0#10'$23##8,48!"%pstring).
Definition s4 : sym_state := snd (snd ex4).

Definition plan : SGP.splan := SGA.mkplan (fst ex1) (SGP.PBranch (SGA.mkplan (fst ex3) (SGP.PEnd 0)) (SGA.mkplan (fst ex4) (SGP.PEnd 1))).
Definition in_foot (b : expr) (k : Z) (w : Z) : bool :=
  existsb (fun r : SR.region => let '(rb, rlo, rlen) := r in (expr_eqb rb b && Z.leb rlo k && Z.leb (k + w) (rlo + rlen))%bool) F0L.
Definition in_kn0 (K : kentry) : bool := existsb (APC.kentry_eqb K) kn0.
Definition SPV : nat := 0%nat.
Definition live (spoff : Z) (b : expr) (k : Z) : bool := (negb (expr_eqb b (EVar SPV)) || Z.leb spoff k)%bool.

Definition cells_of (sF : sym_state) (spoff : Z) : list kentry :=
  List.filter (fun K => match K with
     | KWord (SA b k) w _ => live spoff b k && (in_foot b k (Z.of_nat w) || negb (in_kn0 K))
     | KZero (SA b k) (ELit n) | KFill (SA b k) (ELit n) _ | KBlob (SA b k) (ELit n) _ => live spoff b k && (in_foot b k n || negb (in_kn0 K))
     | KZero (SA b k) _ | KFill (SA b k) _ _ | KBlob (SA b k) _ _ => live spoff b k && (in_foot b k 1 || negb (in_kn0 K))
     | KUnk (SA b k) (ELit n) => live spoff b k && (in_foot b k n || negb (in_kn0 K))
     | KRange _ _ _ | KAlign _ _ => negb (in_kn0 K)
     | _ => false end)%bool (s_know sF).
Definition spoff_of (sF : sym_state) : Z := match nth 2 (s_regs sF) (ELit 0) with EAlu _ (EVar v) (ELit k) => if Nat.eqb v SPV then k else 0 | _ => 0 end.

Definition regs_out0 : list expr := Eval vm_compute in (s_regs s3).
Definition exit_sp_off0 : Z := Eval vm_compute in (spoff_of s3).
Definition cells0 : list kentry := Eval vm_compute in (cells_of s3 exit_sp_off0).
Definition nfresh0 : nat := Eval vm_compute in (s_next s3 - NX0)%nat.
Definition exit_pc0 : Z := Eval vm_compute in (s_pc s3).
Definition ps0 : SR.post_spec := SR.PS 752736 (map (fun i => (i, nth i regs_out0 (ELit 0))) (seq 1 31)) F0L cells0.

Definition regs_out1 : list expr := Eval vm_compute in (s_regs s4).
Definition exit_sp_off1 : Z := Eval vm_compute in (spoff_of s4).
Definition cells1 : list kentry := Eval vm_compute in (cells_of s4 exit_sp_off1).
Definition nfresh1 : nat := Eval vm_compute in (s_next s4 - NX0)%nat.
Definition exit_pc1 : Z := Eval vm_compute in (s_pc s4).
Definition ps1 : SR.post_spec := SR.PS 720296 (map (fun i => (i, nth i regs_out1 (ELit 0))) (seq 1 31)) F0L cells1.

Definition SXALL : list sym_state := [].
Definition mkps (st : sym_state) : SR.post_spec :=
  SR.PS (s_pc st) (map (fun i => (i, nth i (s_regs st) (ELit 0))) (seq 1 31)) F0L (cells_of st (spoff_of st)).
Definition PSS : list SR.post_spec := [ps0; ps1] ++ map mkps SXALL.
Definition ps := ps0. Definition regs_out := regs_out0. Definition cells := cells0. Definition nfresh := nfresh0.

Lemma cert : SGP.cert_ok RSEGS BndT_Eb_000S9.SegItab_Eb_2120cf.IT X_CPY X_SET X_LEN RO_LO RO_HI BF A0 NX0 BR XSTEP SGP.xstep2_none F0 PSS plan 752584 regs0 kn0 = true.
Proof. apply SegPlanFast.SGF.cert_of_fast. vm_cast_no_check (@eq_refl bool true). Qed.

Definition seg_sound_ax := as0_plan_sound_it BndT_Eb_000S9.SegItab_Eb_2120cf.IT BndT_Eb_000S9.SegItab_Eb_2120cf.IT_sound BF NX0 BR XSTEP F0 PSS plan 752584 regs0 kn0 cert (SGP.xstep_none_ok RSEGS NX0 BR F0).
End LibSegEb_brvRD.

Module LibSegEb_brvRD2.
Import ListNotations. Import AX2. Import AX2B.
Open Scope Z_scope.
Unset Lia Cache.
Abbreviation RSEGS := AsanUbsan.M.loaded_segments.
Definition ITR : list (Z * nat) := BndT_Eb_000S9.SegItab_Eb_2120cf.ITR.
Definition IT : itab := BndT_Eb_000S9.SegItab_Eb_2120cf.IT.
Definition ENDS : list Z := [706568].
Definition STOPS1 : list Z := [706568] ++ ENDS.
Definition NX0 : nat := 72.
Definition v0 (k : Z) : expr := EAlu Instr.ALU_ADD (EVar 0) (ELit k).
Definition L : expr := EVar 4.
Definition regs0 : list expr := Eval vm_compute in (SegCodec.run (SegCodec.lst SegCodec.sc_E) ",20#$1+$2-80$3$4$5$6$7$2+$2-80$:$;$<$=#:<808$?$10$11+&6$2?#3#7???8000$2?$24$26$25+$2?#90#8$19$2?#7???8000$1<$1=$1>$1?"%pstring).
Definition kn0 : list kentry := Eval vm_compute in (SegCodec.run (SegCodec.lst SegCodec.sc_kentry) ",15%#10000#13?000!##1460?8,8#7???8000!##146100,4#1'$2#7???7?801080#800000000000&$2#20($2-80#80'$24#69<000#7????????>80&$24#8)##7???7000#100000001000$24##180#&6$24#3#7???8000#3#&6+$24#20#3#7???8000#2<#&6+$24#14#3#7???8000#1($24##180)$2-80#80$24##180'$26#69<000#7??????????0&$26#8)##7???7000#100000001000$26##10#&6$26#3#7???8000#2($26##10)$2-80#80$26##10)$24##180$26##10"%pstring).
Definition ss0 : sym_state := SS 752740 regs0 [] kn0 NX0.
Definition F0 : list SGP.region := [].
Definition F0L : list SR.region := [].
Definition BF : nat := 1000.

Definition BR : list SGP.bfact := [].

Definition XSTEP := SGP.xstep_none.
Definition XSTEP2 := SGP.xstep2_none.
Definition AUTO := SGA.auto RSEGS IT X_CPY X_SET X_LEN RO_LO RO_HI BF STOPS1 ENDS A0 F0.
Definition LOADB := SGP.loadbyte IT BR.
Definition BLOCK := SGP.step1 RSEGS IT X_CPY X_SET X_LEN RO_LO RO_HI BF F0 (SR.SBlock STOPS1).
Set Printing Width 1000000. Set Printing Depth 1000000.

Definition ex1 : list SGA.aitem * (Z * sym_state) := Eval vm_compute in (SegCodec.run (SegCodec.sc_pair (SegCodec.lst SegCodec.sc_aitem) (SegCodec.sc_pair SegCodec.sc_Z SegCodec.sc_sstate)) ",1!!,2#:<808#:<808#5=#:<808,20##;7<78+$2-80$3$4$5$6$7$2+$2-80$25#$24$26#:<808$?$10$11+&6$2?#3#7???8000$2?$24$26$25+$2?#90#8$19$2?#7???8000$1<$1=$1>$1?,,15%#10000#13?000!##1460?8,8#7???8000!##146100,4#1'$2#7???7?801080#800000000000&$2#20($2-80#80'$24#69<000#7????????>80&$24#8)##7???7000#100000001000$24##180#&6$24#3#7???8000#3#&6+$24#20#3#7???8000#2<#&6+$24#14#3#7???8000#1($24##180)$2-80#80$24##180'$26#69<000#7??????????0&$26#8)##7???7000#100000001000$26##10#&6$26#3#7???8000#2($26##10)$2-80#80$26##10)$24##180$26##10,48!"%pstring).
Definition s1 : sym_state := snd (snd ex1).

Definition plan : SGP.splan := SGA.mkplan (fst ex1) (SGP.PEnd 0).
Definition in_foot (b : expr) (k : Z) (w : Z) : bool :=
  existsb (fun r : SR.region => let '(rb, rlo, rlen) := r in (expr_eqb rb b && Z.leb rlo k && Z.leb (k + w) (rlo + rlen))%bool) F0L.
Definition in_kn0 (K : kentry) : bool := existsb (APC.kentry_eqb K) kn0.
Definition SPV : nat := 0%nat.
Definition live (spoff : Z) (b : expr) (k : Z) : bool := (negb (expr_eqb b (EVar SPV)) || Z.leb spoff k)%bool.

Definition cells_of (sF : sym_state) (spoff : Z) : list kentry :=
  List.filter (fun K => match K with
     | KWord (SA b k) w _ => live spoff b k && (in_foot b k (Z.of_nat w) || negb (in_kn0 K))
     | KZero (SA b k) (ELit n) | KFill (SA b k) (ELit n) _ | KBlob (SA b k) (ELit n) _ => live spoff b k && (in_foot b k n || negb (in_kn0 K))
     | KZero (SA b k) _ | KFill (SA b k) _ _ | KBlob (SA b k) _ _ => live spoff b k && (in_foot b k 1 || negb (in_kn0 K))
     | KUnk (SA b k) (ELit n) => live spoff b k && (in_foot b k n || negb (in_kn0 K))
     | KRange _ _ _ | KAlign _ _ => negb (in_kn0 K)
     | _ => false end)%bool (s_know sF).
Definition spoff_of (sF : sym_state) : Z := match nth 2 (s_regs sF) (ELit 0) with EAlu _ (EVar v) (ELit k) => if Nat.eqb v SPV then k else 0 | _ => 0 end.

Definition regs_out0 : list expr := Eval vm_compute in (s_regs s1).
Definition exit_sp_off0 : Z := Eval vm_compute in (spoff_of s1).
Definition cells0 : list kentry := Eval vm_compute in (cells_of s1 exit_sp_off0).
Definition nfresh0 : nat := Eval vm_compute in (s_next s1 - NX0)%nat.
Definition exit_pc0 : Z := Eval vm_compute in (s_pc s1).
Definition ps0 : SR.post_spec := SR.PS 706568 (map (fun i => (i, nth i regs_out0 (ELit 0))) (seq 1 31)) F0L cells0.

Definition SXALL : list sym_state := [].
Definition mkps (st : sym_state) : SR.post_spec :=
  SR.PS (s_pc st) (map (fun i => (i, nth i (s_regs st) (ELit 0))) (seq 1 31)) F0L (cells_of st (spoff_of st)).
Definition PSS : list SR.post_spec := [ps0] ++ map mkps SXALL.
Definition ps := ps0. Definition regs_out := regs_out0. Definition cells := cells0. Definition nfresh := nfresh0.

Lemma cert : SGP.cert_ok RSEGS BndT_Eb_000S9.SegItab_Eb_2120cf.IT X_CPY X_SET X_LEN RO_LO RO_HI BF A0 NX0 BR XSTEP SGP.xstep2_none F0 PSS plan 752740 regs0 kn0 = true.
Proof. apply SegPlanFast.SGF.cert_of_fast. vm_cast_no_check (@eq_refl bool true). Qed.

Definition seg_sound_ax := as0_plan_sound_it BndT_Eb_000S9.SegItab_Eb_2120cf.IT BndT_Eb_000S9.SegItab_Eb_2120cf.IT_sound BF NX0 BR XSTEP F0 PSS plan 752740 regs0 kn0 cert (SGP.xstep_none_ok RSEGS NX0 BR F0).
End LibSegEb_brvRD2.

Module LibSegEb_brvRL.
Import ListNotations. Import AX2. Import AX2B.
Open Scope Z_scope.
Unset Lia Cache.
Abbreviation RSEGS := AsanUbsan.M.loaded_segments.
Definition ITR : list (Z * nat) := BndT_Eb_000S9.SegItab_Eb_2120cf.ITR.
Definition IT : itab := BndT_Eb_000S9.SegItab_Eb_2120cf.IT.
Definition ENDS : list Z := [705440; 720296].
Definition STOPS1 : list Z := [705440; 720296] ++ ENDS.
Definition NX0 : nat := 72.
Definition v0 (k : Z) : expr := EAlu Instr.ALU_ADD (EVar 0) (ELit k).
Definition L : expr := EVar 4.
Definition regs0 : list expr := Eval vm_compute in (SegCodec.run (SegCodec.lst SegCodec.sc_E) ",20#$1+$2-80$3$4$5$6$7$2+$2-80$23$;$<$=$>$?$10$11+&6$2?#3#7???8000$2?$24$26$25+$2?#60#8$19$2?#7???8000$1<$1=$1>$1?"%pstring).
Definition kn0 : list kentry := Eval vm_compute in (SegCodec.run (SegCodec.lst SegCodec.sc_kentry) ",38%#10000#13?000!##1460?8,8#7???8000!##146100,4#1'$2#7???7?801080#800000000000&$2#20($2-80#80'$24#69<000#7????????>80&$24#8)##7???7000#100000001000$24##180#&6$24#3#7???8000#3#&6+$24#20#3#7???8000#2<#&6+$24#14#3#7???8000#1($24##180)$2-80#80$24##180'$26#69<000#7??????????0&$26#8)##7???7000#100000001000$26##10#&6$26#3#7???8000#2($26##10)$2-80#80$26##10)$24##180$26##10'$2?#69<000#7????????>00&$2?#20,$2?##200($2?##200)##7???7000#100000001000$2?##200(&6$2?#3#7???8000#40!$2?#1?8,8$30'$30#1000#7???????????($30##1)##7???7000#100000001000$30##1)$2?##200$30##1)$2-80#80$2?##200)$2-80#80$30##1)$24##180$2?##200)$24##180$30##1)&6$24#3#7???8000#30&6$2?#3#7???8000#40)$26##10$2?##200)$26##10$30##1)&6$26#3#7???8000#2&6$2?#3#7???8000#40)$2?##200##10000#12?000'$25#69<000#7??????????8&$25#8)##7???7000#100000001000$25##8#&6$25#3#7???8000#1($25##8)$2-80#80$25##8!$25#,8#137=80###8001>?;0#10)$24##180$25##8)$26##10$25##8)$2?##200$25##8)$30##1$25##8)&6$2?#3#7???8000#40&6$25#3#7???8000#1)&6$2?#3#7???8000#40##8001>?;0#10'$23##8"%pstring).
Definition ss0 : sym_state := SS 752288 regs0 [] kn0 NX0.
Definition F0 : list SGP.region := [].
Definition F0L : list SR.region := [].
Definition BF : nat := 1000.

Definition BR : list SGP.bfact := [].

Definition XSTEP := SGP.xstep_none.
Definition XSTEP2 := SGP.xstep2_none.
Definition AUTO := SGA.auto RSEGS IT X_CPY X_SET X_LEN RO_LO RO_HI BF STOPS1 ENDS A0 F0.
Definition LOADB := SGP.loadbyte IT BR.
Definition BLOCK := SGP.step1 RSEGS IT X_CPY X_SET X_LEN RO_LO RO_HI BF F0 (SR.SBlock STOPS1).
Set Printing Width 1000000. Set Printing Depth 1000000.

Definition ex1 : list SGA.aitem * (Z * sym_state) := Eval vm_compute in (SegCodec.run (SegCodec.sc_pair (SegCodec.lst SegCodec.sc_aitem) (SegCodec.sc_pair SegCodec.sc_Z SegCodec.sc_sstate)) ",#5;#;7::0,20#$1+$2-80$3$4$5$6$7$2+$2-80$23$;$<$=$>$?$10$11+&6$2?#3#7???8000$2?$24$26$25+$2?#60#8$19$2?#7???8000$1<$1=$1>$1?,,38%#10000#13?000!##1460?8,8#7???8000!##146100,4#1'$2#7???7?801080#800000000000&$2#20($2-80#80'$24#69<000#7????????>80&$24#8)##7???7000#100000001000$24##180#&6$24#3#7???8000#3#&6+$24#20#3#7???8000#2<#&6+$24#14#3#7???8000#1($24##180)$2-80#80$24##180'$26#69<000#7??????????0&$26#8)##7???7000#100000001000$26##10#&6$26#3#7???8000#2($26##10)$2-80#80$26##10)$24##180$26##10'$2?#69<000#7????????>00&$2?#20,$2?##200($2?##200)##7???7000#100000001000$2?##200(&6$2?#3#7???8000#40!$2?#1?8,8$30'$30#1000#7???????????($30##1)##7???7000#100000001000$30##1)$2?##200$30##1)$2-80#80$2?##200)$2-80#80$30##1)$24##180$2?##200)$24##180$30##1)&6$24#3#7???8000#30&6$2?#3#7???8000#40)$26##10$2?##200)$26##10$30##1)&6$26#3#7???8000#2&6$2?#3#7???8000#40)$2?##200##10000#12?000'$25#69<000#7??????????8&$25#8)##7???7000#100000001000$25##8#&6$25#3#7???8000#1($25##8)$2-80#80$25##8!$25#,8#137=80###8001>?;0#10)$24##180$25##8)$26##10$25##8)$2?##200$25##8)$30##1$25##8)&6$2?#3#7???8000#40&6$25#3#7???8000#1)&6$2?#3#7???8000#40##8001>?;0#10'$23##8,48!"%pstring).
Definition s1 : sym_state := snd (snd ex1).

Definition arms2 := Eval vm_compute in (match SGP.branch_probe IT s1 with Some e => SGP.case_arms s1 e 0 | None => None end).
Definition f2 : sym_state := match arms2 with Some (Some s, _) => s | _ => s1 end.
Definition t2 : sym_state := match arms2 with Some (_, Some s) => s | _ => s1 end.

Definition ex3 : list SGA.aitem * (Z * sym_state) := Eval vm_compute in (SegCodec.run (SegCodec.sc_pair (SegCodec.lst SegCodec.sc_aitem) (SegCodec.sc_pair SegCodec.sc_Z SegCodec.sc_sstate)) ",1!!,4#:<3:0#:?=:8#:<3:0#:?=:8#5=#:<3:0,20##;7;4<+$2-80$3$4$5$6$7$2+$2-80$25&8&8+@#100000000000000$48@#10000000000&9$48#??00&8@#1000000&9$48#??0000@#100000000%6$48#18&8+&9&6$48#18#??0000@#1000000%6&6$48#8#18&8&9&6$48#28#??00&6$48#38#$24$26#:<3:0&9&6$48#28#??00$11+&6$2?#3#7???8000$2?$24$26$25+$2?#60#8$19$2?#7???8000$1<$1=$1>$1?,,39'&4&1$23#8#1#1#1%#10000#13?000!##1460?8,8#7???8000!##146100,4#1'$2#7???7?801080#800000000000&$2#20($2-80#80'$24#69<000#7????????>80&$24#8)##7???7000#100000001000$24##180#&6$24#3#7???8000#3#&6+$24#20#3#7???8000#2<#&6+$24#14#3#7???8000#1($24##180)$2-80#80$24##180'$26#69<000#7??????????0&$26#8)##7???7000#100000001000$26##10#&6$26#3#7???8000#2($26##10)$2-80#80$26##10)$24##180$26##10'$2?#69<000#7????????>00&$2?#20,$2?##200($2?##200)##7???7000#100000001000$2?##200(&6$2?#3#7???8000#40!$2?#1?8,8$30'$30#1000#7???????????($30##1)##7???7000#100000001000$30##1)$2?##200$30##1)$2-80#80$2?##200)$2-80#80$30##1)$24##180$2?##200)$24##180$30##1)&6$24#3#7???8000#30&6$2?#3#7???8000#40)$26##10$2?##200)$26##10$30##1)&6$26#3#7???8000#2&6$2?#3#7???8000#40)$2?##200##10000#12?000'$25#69<000#7??????????8&$25#8)##7???7000#100000001000$25##8#&6$25#3#7???8000#1($25##8)$2-80#80$25##8!$25#,8#137=80###8001>?;0#10)$24##180$25##8)$26##10$25##8)$2?##200$25##8)$30##1$25##8)&6$2?#3#7???8000#40&6$25#3#7???8000#1)&6$2?#3#7???8000#40##8001>?;0#10'$23##8,49!"%pstring).
Definition s3 : sym_state := snd (snd ex3).

Definition ex4 : list SGA.aitem * (Z * sym_state) := Eval vm_compute in (SegCodec.run (SegCodec.sc_pair (SegCodec.lst SegCodec.sc_aitem) (SegCodec.sc_pair SegCodec.sc_Z SegCodec.sc_sstate)) ",1!!,4#:<3:0#:?=:8#:<3:0#:?=:8#5=#:?=:8,20##;809<+$2-80$3$4$5$6$7$2+$2-80$26#1$<$=$>$?$10$11+&6$2?#3#7???8000$2?$24$26$25+$2?#60#8$19$2?#7???8000$1<$1=$1>$1?,,39'&4&1$23#8#1##%#10000#13?000!##1460?8,8#7???8000!##146100,4#1'$2#7???7?801080#800000000000&$2#20($2-80#80'$24#69<000#7????????>80&$24#8)##7???7000#100000001000$24##180#&6$24#3#7???8000#3#&6+$24#20#3#7???8000#2<#&6+$24#14#3#7???8000#1($24##180)$2-80#80$24##180'$26#69<000#7??????????0&$26#8)##7???7000#100000001000$26##10#&6$26#3#7???8000#2($26##10)$2-80#80$26##10)$24##180$26##10'$2?#69<000#7????????>00&$2?#20,$2?##200($2?##200)##7???7000#100000001000$2?##200(&6$2?#3#7???8000#40!$2?#1?8,8$30'$30#1000#7???????????($30##1)##7???7000#100000001000$30##1)$2?##200$30##1)$2-80#80$2?##200)$2-80#80$30##1)$24##180$2?##200)$24##180$30##1)&6$24#3#7???8000#30&6$2?#3#7???8000#40)$26##10$2?##200)$26##10$30##1)&6$26#3#7???8000#2&6$2?#3#7???8000#40)$2?##200##10000#12?000'$25#69<000#7??????????8&$25#8)##7???7000#100000001000$25##8#&6$25#3#7???8000#1($25##8)$2-80#80$25##8!$25#,8#137=80###8001>?;0#10)$24##180$25##8)$26##10$25##8)$2?##200$25##8)$30##1$25##8)&6$2?#3#7???8000#40&6$25#3#7???8000#1)&6$2?#3#7???8000#40##8001>?;0#10'$23##8,48!"%pstring).
Definition s4 : sym_state := snd (snd ex4).

Definition plan : SGP.splan := SGA.mkplan (fst ex1) (SGP.PBranch (SGA.mkplan (fst ex3) (SGP.PEnd 0)) (SGA.mkplan (fst ex4) (SGP.PEnd 1))).
Definition in_foot (b : expr) (k : Z) (w : Z) : bool :=
  existsb (fun r : SR.region => let '(rb, rlo, rlen) := r in (expr_eqb rb b && Z.leb rlo k && Z.leb (k + w) (rlo + rlen))%bool) F0L.
Definition in_kn0 (K : kentry) : bool := existsb (APC.kentry_eqb K) kn0.
Definition SPV : nat := 0%nat.
Definition live (spoff : Z) (b : expr) (k : Z) : bool := (negb (expr_eqb b (EVar SPV)) || Z.leb spoff k)%bool.

Definition cells_of (sF : sym_state) (spoff : Z) : list kentry :=
  List.filter (fun K => match K with
     | KWord (SA b k) w _ => live spoff b k && (in_foot b k (Z.of_nat w) || negb (in_kn0 K))
     | KZero (SA b k) (ELit n) | KFill (SA b k) (ELit n) _ | KBlob (SA b k) (ELit n) _ => live spoff b k && (in_foot b k n || negb (in_kn0 K))
     | KZero (SA b k) _ | KFill (SA b k) _ _ | KBlob (SA b k) _ _ => live spoff b k && (in_foot b k 1 || negb (in_kn0 K))
     | KUnk (SA b k) (ELit n) => live spoff b k && (in_foot b k n || negb (in_kn0 K))
     | KRange _ _ _ | KAlign _ _ => negb (in_kn0 K)
     | _ => false end)%bool (s_know sF).
Definition spoff_of (sF : sym_state) : Z := match nth 2 (s_regs sF) (ELit 0) with EAlu _ (EVar v) (ELit k) => if Nat.eqb v SPV then k else 0 | _ => 0 end.

Definition regs_out0 : list expr := Eval vm_compute in (s_regs s3).
Definition exit_sp_off0 : Z := Eval vm_compute in (spoff_of s3).
Definition cells0 : list kentry := Eval vm_compute in (cells_of s3 exit_sp_off0).
Definition nfresh0 : nat := Eval vm_compute in (s_next s3 - NX0)%nat.
Definition exit_pc0 : Z := Eval vm_compute in (s_pc s3).
Definition ps0 : SR.post_spec := SR.PS 705440 (map (fun i => (i, nth i regs_out0 (ELit 0))) (seq 1 31)) F0L cells0.

Definition regs_out1 : list expr := Eval vm_compute in (s_regs s4).
Definition exit_sp_off1 : Z := Eval vm_compute in (spoff_of s4).
Definition cells1 : list kentry := Eval vm_compute in (cells_of s4 exit_sp_off1).
Definition nfresh1 : nat := Eval vm_compute in (s_next s4 - NX0)%nat.
Definition exit_pc1 : Z := Eval vm_compute in (s_pc s4).
Definition ps1 : SR.post_spec := SR.PS 720296 (map (fun i => (i, nth i regs_out1 (ELit 0))) (seq 1 31)) F0L cells1.

Definition SXALL : list sym_state := [].
Definition mkps (st : sym_state) : SR.post_spec :=
  SR.PS (s_pc st) (map (fun i => (i, nth i (s_regs st) (ELit 0))) (seq 1 31)) F0L (cells_of st (spoff_of st)).
Definition PSS : list SR.post_spec := [ps0; ps1] ++ map mkps SXALL.
Definition ps := ps0. Definition regs_out := regs_out0. Definition cells := cells0. Definition nfresh := nfresh0.

Lemma cert : SGP.cert_ok RSEGS BndT_Eb_000S9.SegItab_Eb_2120cf.IT X_CPY X_SET X_LEN RO_LO RO_HI BF A0 NX0 BR XSTEP SGP.xstep2_none F0 PSS plan 752288 regs0 kn0 = true.
Proof. apply SegPlanFast.SGF.cert_of_fast. vm_cast_no_check (@eq_refl bool true). Qed.

Definition seg_sound_ax := as0_plan_sound_it BndT_Eb_000S9.SegItab_Eb_2120cf.IT BndT_Eb_000S9.SegItab_Eb_2120cf.IT_sound BF NX0 BR XSTEP F0 PSS plan 752288 regs0 kn0 cert (SGP.xstep_none_ok RSEGS NX0 BR F0).
End LibSegEb_brvRL.

Module LibSegEb_brvRd.
Import ListNotations. Import AX2. Import AX2B.
Open Scope Z_scope.
Unset Lia Cache.
Abbreviation RSEGS := AsanUbsan.M.loaded_segments.
Definition ITR : list (Z * nat) := BndT_Eb_000S9.SegItab_Eb_2120cf.ITR.
Definition IT : itab := BndT_Eb_000S9.SegItab_Eb_2120cf.IT.
Definition ENDS : list Z := [753136; 720296].
Definition STOPS1 : list Z := [753136; 720296] ++ ENDS.
Definition NX0 : nat := 72.
Definition v0 (k : Z) : expr := EAlu Instr.ALU_ADD (EVar 0) (ELit k).
Definition L : expr := EVar 4.
Definition regs0 : list expr := Eval vm_compute in (SegCodec.run (SegCodec.lst SegCodec.sc_E) ",20#$1+$2-80$3$4$5$6$7$2+$2-80$23$;$<$=$>$?$10$11+&6$2?#3#7???8000$2?$24$26$25+$2?#80#4$19$2?#7???8000$1<$1=$1>$1?"%pstring).
Definition kn0 : list kentry := Eval vm_compute in (SegCodec.run (SegCodec.lst SegCodec.sc_kentry) ",38%#10000#13?000!##1460?8,8#7???8000!##146100,4#1'$2#7???7?801080#800000000000&$2#20($2-80#80'$24#69<000#7????????>80&$24#8)##7???7000#100000001000$24##180#&6$24#3#7???8000#3#&6+$24#20#3#7???8000#2<#&6+$24#14#3#7???8000#1($24##180)$2-80#80$24##180'$26#69<000#7??????????0&$26#8)##7???7000#100000001000$26##10#&6$26#3#7???8000#2($26##10)$2-80#80$26##10)$24##180$26##10'$2?#69<000#7????????>00&$2?#20,$2?##200($2?##200)##7???7000#100000001000$2?##200(&6$2?#3#7???8000#40!$2?#1?8,8$30'$30#1000#7???????????($30##1)##7???7000#100000001000$30##1)$2?##200$30##1)$2-80#80$2?##200)$2-80#80$30##1)$24##180$2?##200)$24##180$30##1)&6$24#3#7???8000#30&6$2?#3#7???8000#40)$26##10$2?##200)$26##10$30##1)&6$26#3#7???8000#2&6$2?#3#7???8000#40)$2?##200##10000#12?000'$25#69<000#7??????????8&$25#8)##7???7000#100000001000$25##8#&6$25#3#7???8000#1($25##8)$2-80#80$25##8!$25#,8#137=80###8001>?;0#10)$24##180$25##8)$26##10$25##8)$2?##200$25##8)$30##1$25##8)&6$2?#3#7???8000#40&6$25#3#7???8000#1)&6$2?#3#7???8000#40##8001>?;0#10'$23##4"%pstring).
Definition ss0 : sym_state := SS 753040 regs0 [] kn0 NX0.
Definition F0 : list SGP.region := [].
Definition F0L : list SR.region := [].
Definition BF : nat := 1000.

Definition BR : list SGP.bfact := [].

Definition XSTEP := SGP.xstep_none.
Definition XSTEP2 := SGP.xstep2_none.
Definition AUTO := SGA.auto RSEGS IT X_CPY X_SET X_LEN RO_LO RO_HI BF STOPS1 ENDS A0 F0.
Definition LOADB := SGP.loadbyte IT BR.
Definition BLOCK := SGP.step1 RSEGS IT X_CPY X_SET X_LEN RO_LO RO_HI BF F0 (SR.SBlock STOPS1).
Set Printing Width 1000000. Set Printing Depth 1000000.

Definition ex1 : list SGA.aitem * (Z * sym_state) := Eval vm_compute in (SegCodec.run (SegCodec.sc_pair (SegCodec.lst SegCodec.sc_aitem) (SegCodec.sc_pair SegCodec.sc_Z SegCodec.sc_sstate)) ",#5;#;7=90,20#$1+$2-80$3$4$5$6$7$2+$2-80$23$;$<$=$>$?$10$11+&6$2?#3#7???8000$2?$24$26$25+$2?#80#4$19$2?#7???8000$1<$1=$1>$1?,,38%#10000#13?000!##1460?8,8#7???8000!##146100,4#1'$2#7???7?801080#800000000000&$2#20($2-80#80'$24#69<000#7????????>80&$24#8)##7???7000#100000001000$24##180#&6$24#3#7???8000#3#&6+$24#20#3#7???8000#2<#&6+$24#14#3#7???8000#1($24##180)$2-80#80$24##180'$26#69<000#7??????????0&$26#8)##7???7000#100000001000$26##10#&6$26#3#7???8000#2($26##10)$2-80#80$26##10)$24##180$26##10'$2?#69<000#7????????>00&$2?#20,$2?##200($2?##200)##7???7000#100000001000$2?##200(&6$2?#3#7???8000#40!$2?#1?8,8$30'$30#1000#7???????????($30##1)##7???7000#100000001000$30##1)$2?##200$30##1)$2-80#80$2?##200)$2-80#80$30##1)$24##180$2?##200)$24##180$30##1)&6$24#3#7???8000#30&6$2?#3#7???8000#40)$26##10$2?##200)$26##10$30##1)&6$26#3#7???8000#2&6$2?#3#7???8000#40)$2?##200##10000#12?000'$25#69<000#7??????????8&$25#8)##7???7000#100000001000$25##8#&6$25#3#7???8000#1($25##8)$2-80#80$25##8!$25#,8#137=80###8001>?;0#10)$24##180$25##8)$26##10$25##8)$2?##200$25##8)$30##1$25##8)&6$2?#3#7???8000#40&6$25#3#7???8000#1)&6$2?#3#7???8000#40##8001>?;0#10'$23##4,48!"%pstring).
Definition s1 : sym_state := snd (snd ex1).

Definition arms2 := Eval vm_compute in (match SGP.branch_probe IT s1 with Some e => SGP.case_arms s1 e 0 | None => None end).
Definition f2 : sym_state := match arms2 with Some (Some s, _) => s | _ => s1 end.
Definition t2 : sym_state := match arms2 with Some (_, Some s) => s | _ => s1 end.

Definition ex3 : list SGA.aitem * (Z * sym_state) := Eval vm_compute in (SegCodec.run (SegCodec.sc_pair (SegCodec.lst SegCodec.sc_aitem) (SegCodec.sc_pair SegCodec.sc_Z SegCodec.sc_sstate)) ",1!!,4#;7=?0#:?=:8#;7=?0#:?=:8#5=#;7=?0,20#$1+$2-80$3$4$5$6$7$2+$2-80#137=;0&8+@#1000000$48@#100&9$48#??00&8&9&6$48#8#??00%6$48#18@#100&9$48#??00&8&9&6$48#8#??00%6$48#18#:<808$?$10$11+&6$2?#3#7???8000$2?$24$26$25+$2?#80#4$19$2?#7???8000$1<$1=$1>$1?,,39'&4&1$23#4#1#1#1%#10000#13?000!##1460?8,8#7???8000!##146100,4#1'$2#7???7?801080#800000000000&$2#20($2-80#80'$24#69<000#7????????>80&$24#8)##7???7000#100000001000$24##180#&6$24#3#7???8000#3#&6+$24#20#3#7???8000#2<#&6+$24#14#3#7???8000#1($24##180)$2-80#80$24##180'$26#69<000#7??????????0&$26#8)##7???7000#100000001000$26##10#&6$26#3#7???8000#2($26##10)$2-80#80$26##10)$24##180$26##10'$2?#69<000#7????????>00&$2?#20,$2?##200($2?##200)##7???7000#100000001000$2?##200(&6$2?#3#7???8000#40!$2?#1?8,8$30'$30#1000#7???????????($30##1)##7???7000#100000001000$30##1)$2?##200$30##1)$2-80#80$2?##200)$2-80#80$30##1)$24##180$2?##200)$24##180$30##1)&6$24#3#7???8000#30&6$2?#3#7???8000#40)$26##10$2?##200)$26##10$30##1)&6$26#3#7???8000#2&6$2?#3#7???8000#40)$2?##200##10000#12?000'$25#69<000#7??????????8&$25#8)##7???7000#100000001000$25##8#&6$25#3#7???8000#1($25##8)$2-80#80$25##8!$25#,8#137=80###8001>?;0#10)$24##180$25##8)$26##10$25##8)$2?##200$25##8)$30##1$25##8)&6$2?#3#7???8000#40&6$25#3#7???8000#1)&6$2?#3#7???8000#40##8001>?;0#10'$23##4,49!"%pstring).
Definition s3 : sym_state := snd (snd ex3).

Definition ex4 : list SGA.aitem * (Z * sym_state) := Eval vm_compute in (SegCodec.run (SegCodec.sc_pair (SegCodec.lst SegCodec.sc_aitem) (SegCodec.sc_pair SegCodec.sc_Z SegCodec.sc_sstate)) ",1!!,4#;7=?0#:?=:8#;7=?0#:?=:8#5=#:?=:8,20##;8150+$2-80$3$4$5$6$7$2+$2-80$26#1$<$=$>$?$10$11+&6$2?#3#7???8000$2?$24$26$25+$2?#80#4$19$2?#7???8000$1<$1=$1>$1?,,39'&4&1$23#4#1##%#10000#13?000!##1460?8,8#7???8000!##146100,4#1'$2#7???7?801080#800000000000&$2#20($2-80#80'$24#69<000#7????????>80&$24#8)##7???7000#100000001000$24##180#&6$24#3#7???8000#3#&6+$24#20#3#7???8000#2<#&6+$24#14#3#7???8000#1($24##180)$2-80#80$24##180'$26#69<000#7??????????0&$26#8)##7???7000#100000001000$26##10#&6$26#3#7???8000#2($26##10)$2-80#80$26##10)$24##180$26##10'$2?#69<000#7????????>00&$2?#20,$2?##200($2?##200)##7???7000#100000001000$2?##200(&6$2?#3#7???8000#40!$2?#1?8,8$30'$30#1000#7???????????($30##1)##7???7000#100000001000$30##1)$2?##200$30##1)$2-80#80$2?##200)$2-80#80$30##1)$24##180$2?##200)$24##180$30##1)&6$24#3#7???8000#30&6$2?#3#7???8000#40)$26##10$2?##200)$26##10$30##1)&6$26#3#7???8000#2&6$2?#3#7???8000#40)$2?##200##10000#12?000'$25#69<000#7??????????8&$25#8)##7???7000#100000001000$25##8#&6$25#3#7???8000#1($25##8)$2-80#80$25##8!$25#,8#137=80###8001>?;0#10)$24##180$25##8)$26##10$25##8)$2?##200$25##8)$30##1$25##8)&6$2?#3#7???8000#40&6$25#3#7???8000#1)&6$2?#3#7???8000#40##8001>?;0#10'$23##4,48!"%pstring).
Definition s4 : sym_state := snd (snd ex4).

Definition plan : SGP.splan := SGA.mkplan (fst ex1) (SGP.PBranch (SGA.mkplan (fst ex3) (SGP.PEnd 0)) (SGA.mkplan (fst ex4) (SGP.PEnd 1))).
Definition in_foot (b : expr) (k : Z) (w : Z) : bool :=
  existsb (fun r : SR.region => let '(rb, rlo, rlen) := r in (expr_eqb rb b && Z.leb rlo k && Z.leb (k + w) (rlo + rlen))%bool) F0L.
Definition in_kn0 (K : kentry) : bool := existsb (APC.kentry_eqb K) kn0.
Definition SPV : nat := 0%nat.
Definition live (spoff : Z) (b : expr) (k : Z) : bool := (negb (expr_eqb b (EVar SPV)) || Z.leb spoff k)%bool.

Definition cells_of (sF : sym_state) (spoff : Z) : list kentry :=
  List.filter (fun K => match K with
     | KWord (SA b k) w _ => live spoff b k && (in_foot b k (Z.of_nat w) || negb (in_kn0 K))
     | KZero (SA b k) (ELit n) | KFill (SA b k) (ELit n) _ | KBlob (SA b k) (ELit n) _ => live spoff b k && (in_foot b k n || negb (in_kn0 K))
     | KZero (SA b k) _ | KFill (SA b k) _ _ | KBlob (SA b k) _ _ => live spoff b k && (in_foot b k 1 || negb (in_kn0 K))
     | KUnk (SA b k) (ELit n) => live spoff b k && (in_foot b k n || negb (in_kn0 K))
     | KRange _ _ _ | KAlign _ _ => negb (in_kn0 K)
     | _ => false end)%bool (s_know sF).
Definition spoff_of (sF : sym_state) : Z := match nth 2 (s_regs sF) (ELit 0) with EAlu _ (EVar v) (ELit k) => if Nat.eqb v SPV then k else 0 | _ => 0 end.

Definition regs_out0 : list expr := Eval vm_compute in (s_regs s3).
Definition exit_sp_off0 : Z := Eval vm_compute in (spoff_of s3).
Definition cells0 : list kentry := Eval vm_compute in (cells_of s3 exit_sp_off0).
Definition nfresh0 : nat := Eval vm_compute in (s_next s3 - NX0)%nat.
Definition exit_pc0 : Z := Eval vm_compute in (s_pc s3).
Definition ps0 : SR.post_spec := SR.PS 753136 (map (fun i => (i, nth i regs_out0 (ELit 0))) (seq 1 31)) F0L cells0.

Definition regs_out1 : list expr := Eval vm_compute in (s_regs s4).
Definition exit_sp_off1 : Z := Eval vm_compute in (spoff_of s4).
Definition cells1 : list kentry := Eval vm_compute in (cells_of s4 exit_sp_off1).
Definition nfresh1 : nat := Eval vm_compute in (s_next s4 - NX0)%nat.
Definition exit_pc1 : Z := Eval vm_compute in (s_pc s4).
Definition ps1 : SR.post_spec := SR.PS 720296 (map (fun i => (i, nth i regs_out1 (ELit 0))) (seq 1 31)) F0L cells1.

Definition SXALL : list sym_state := [].
Definition mkps (st : sym_state) : SR.post_spec :=
  SR.PS (s_pc st) (map (fun i => (i, nth i (s_regs st) (ELit 0))) (seq 1 31)) F0L (cells_of st (spoff_of st)).
Definition PSS : list SR.post_spec := [ps0; ps1] ++ map mkps SXALL.
Definition ps := ps0. Definition regs_out := regs_out0. Definition cells := cells0. Definition nfresh := nfresh0.

Lemma cert : SGP.cert_ok RSEGS BndT_Eb_000S9.SegItab_Eb_2120cf.IT X_CPY X_SET X_LEN RO_LO RO_HI BF A0 NX0 BR XSTEP SGP.xstep2_none F0 PSS plan 753040 regs0 kn0 = true.
Proof. apply SegPlanFast.SGF.cert_of_fast. vm_cast_no_check (@eq_refl bool true). Qed.

Definition seg_sound_ax := as0_plan_sound_it BndT_Eb_000S9.SegItab_Eb_2120cf.IT BndT_Eb_000S9.SegItab_Eb_2120cf.IT_sound BF NX0 BR XSTEP F0 PSS plan 753040 regs0 kn0 cert (SGP.xstep_none_ok RSEGS NX0 BR F0).
End LibSegEb_brvRd.

Module LibSegEb_brvRd2.
Import ListNotations. Import AX2. Import AX2B.
Open Scope Z_scope.
Unset Lia Cache.
Abbreviation RSEGS := AsanUbsan.M.loaded_segments.
Definition ITR : list (Z * nat) := BndT_Eb_000S9.SegItab_Eb_2120cf.ITR.
Definition IT : itab := BndT_Eb_000S9.SegItab_Eb_2120cf.IT.
Definition ENDS : list Z := [706568].
Definition STOPS1 : list Z := [706568] ++ ENDS.
Definition NX0 : nat := 72.
Definition v0 (k : Z) : expr := EAlu Instr.ALU_ADD (EVar 0) (ELit k).
Definition L : expr := EVar 4.
Definition regs0 : list expr := Eval vm_compute in (SegCodec.run (SegCodec.lst SegCodec.sc_E) ",20#$1+$2-80$3$4$5$6$7$2+$2-80$:$;$<$=#:<808$?$10$11+&6$2?#3#7???8000$2?$24$26$25+$2?#80#4$19$2?#7???8000$1<$1=$1>$1?"%pstring).
Definition kn0 : list kentry := Eval vm_compute in (SegCodec.run (SegCodec.lst SegCodec.sc_kentry) ",15%#10000#13?000!##1460?8,8#7???8000!##146100,4#1'$2#7???7?801080#800000000000&$2#20($2-80#80'$24#69<000#7????????>80&$24#8)##7???7000#100000001000$24##180#&6$24#3#7???8000#3#&6+$24#20#3#7???8000#2<#&6+$24#14#3#7???8000#1($24##180)$2-80#80$24##180'$26#69<000#7??????????0&$26#8)##7???7000#100000001000$26##10#&6$26#3#7???8000#2($26##10)$2-80#80$26##10)$24##180$26##10"%pstring).
Definition ss0 : sym_state := SS 753144 regs0 [] kn0 NX0.
Definition F0 : list SGP.region := [].
Definition F0L : list SR.region := [].
Definition BF : nat := 1000.

Definition BR : list SGP.bfact := [].

Definition XSTEP := SGP.xstep_none.
Definition XSTEP2 := SGP.xstep2_none.
Definition AUTO := SGA.auto RSEGS IT X_CPY X_SET X_LEN RO_LO RO_HI BF STOPS1 ENDS A0 F0.
Definition LOADB := SGP.loadbyte IT BR.
Definition BLOCK := SGP.step1 RSEGS IT X_CPY X_SET X_LEN RO_LO RO_HI BF F0 (SR.SBlock STOPS1).
Set Printing Width 1000000. Set Printing Depth 1000000.

Definition ex1 : list SGA.aitem * (Z * sym_state) := Eval vm_compute in (SegCodec.run (SegCodec.sc_pair (SegCodec.lst SegCodec.sc_aitem) (SegCodec.sc_pair SegCodec.sc_Z SegCodec.sc_sstate)) ",1!!,2#:<808#:<808#5=#:<808,20##;7>0<+$2-80$3$4$5$6$7$2+$2-80$25#$24$26#:<808$?$10$11+&6$2?#3#7???8000$2?$24$26$25+$2?#80#4$19$2?#7???8000$1<$1=$1>$1?,,15%#10000#13?000!##1460?8,8#7???8000!##146100,4#1'$2#7???7?801080#800000000000&$2#20($2-80#80'$24#69<000#7????????>80&$24#8)##7???7000#100000001000$24##180#&6$24#3#7???8000#3#&6+$24#20#3#7???8000#2<#&6+$24#14#3#7???8000#1($24##180)$2-80#80$24##180'$26#69<000#7??????????0&$26#8)##7???7000#100000001000$26##10#&6$26#3#7???8000#2($26##10)$2-80#80$26##10)$24##180$26##10,48!"%pstring).
Definition s1 : sym_state := snd (snd ex1).

Definition plan : SGP.splan := SGA.mkplan (fst ex1) (SGP.PEnd 0).
Definition in_foot (b : expr) (k : Z) (w : Z) : bool :=
  existsb (fun r : SR.region => let '(rb, rlo, rlen) := r in (expr_eqb rb b && Z.leb rlo k && Z.leb (k + w) (rlo + rlen))%bool) F0L.
Definition in_kn0 (K : kentry) : bool := existsb (APC.kentry_eqb K) kn0.
Definition SPV : nat := 0%nat.
Definition live (spoff : Z) (b : expr) (k : Z) : bool := (negb (expr_eqb b (EVar SPV)) || Z.leb spoff k)%bool.

Definition cells_of (sF : sym_state) (spoff : Z) : list kentry :=
  List.filter (fun K => match K with
     | KWord (SA b k) w _ => live spoff b k && (in_foot b k (Z.of_nat w) || negb (in_kn0 K))
     | KZero (SA b k) (ELit n) | KFill (SA b k) (ELit n) _ | KBlob (SA b k) (ELit n) _ => live spoff b k && (in_foot b k n || negb (in_kn0 K))
     | KZero (SA b k) _ | KFill (SA b k) _ _ | KBlob (SA b k) _ _ => live spoff b k && (in_foot b k 1 || negb (in_kn0 K))
     | KUnk (SA b k) (ELit n) => live spoff b k && (in_foot b k n || negb (in_kn0 K))
     | KRange _ _ _ | KAlign _ _ => negb (in_kn0 K)
     | _ => false end)%bool (s_know sF).
Definition spoff_of (sF : sym_state) : Z := match nth 2 (s_regs sF) (ELit 0) with EAlu _ (EVar v) (ELit k) => if Nat.eqb v SPV then k else 0 | _ => 0 end.

Definition regs_out0 : list expr := Eval vm_compute in (s_regs s1).
Definition exit_sp_off0 : Z := Eval vm_compute in (spoff_of s1).
Definition cells0 : list kentry := Eval vm_compute in (cells_of s1 exit_sp_off0).
Definition nfresh0 : nat := Eval vm_compute in (s_next s1 - NX0)%nat.
Definition exit_pc0 : Z := Eval vm_compute in (s_pc s1).
Definition ps0 : SR.post_spec := SR.PS 706568 (map (fun i => (i, nth i regs_out0 (ELit 0))) (seq 1 31)) F0L cells0.

Definition SXALL : list sym_state := [].
Definition mkps (st : sym_state) : SR.post_spec :=
  SR.PS (s_pc st) (map (fun i => (i, nth i (s_regs st) (ELit 0))) (seq 1 31)) F0L (cells_of st (spoff_of st)).
Definition PSS : list SR.post_spec := [ps0] ++ map mkps SXALL.
Definition ps := ps0. Definition regs_out := regs_out0. Definition cells := cells0. Definition nfresh := nfresh0.

Lemma cert : SGP.cert_ok RSEGS BndT_Eb_000S9.SegItab_Eb_2120cf.IT X_CPY X_SET X_LEN RO_LO RO_HI BF A0 NX0 BR XSTEP SGP.xstep2_none F0 PSS plan 753144 regs0 kn0 = true.
Proof. apply SegPlanFast.SGF.cert_of_fast. vm_cast_no_check (@eq_refl bool true). Qed.

Definition seg_sound_ax := as0_plan_sound_it BndT_Eb_000S9.SegItab_Eb_2120cf.IT BndT_Eb_000S9.SegItab_Eb_2120cf.IT_sound BF NX0 BR XSTEP F0 PSS plan 753144 regs0 kn0 cert (SGP.xstep_none_ok RSEGS NX0 BR F0).
End LibSegEb_brvRd2.

Module LibSegEb_brvSF.
Import ListNotations. Import AX2. Import AX2B.
Open Scope Z_scope.
Unset Lia Cache.
Abbreviation RSEGS := AsanUbsan.M.loaded_segments.
Definition ITR : list (Z * nat) := BndT_Eb_000S9.SegItab_Eb_2120cf.ITR.
Definition IT : itab := BndT_Eb_000S9.SegItab_Eb_2120cf.IT.
Definition ENDS : list Z := [761012; 720296].
Definition STOPS1 : list Z := [761012; 720296] ++ ENDS.
Definition NX0 : nat := 72.
Definition v0 (k : Z) : expr := EAlu Instr.ALU_ADD (EVar 0) (ELit k).
Definition L : expr := EVar 4.
Definition regs0 : list expr := Eval vm_compute in (SegCodec.run (SegCodec.lst SegCodec.sc_E) ",20#$1+$2-80$3$4$5$6$7$2+$2-80$22$23$<$=$>$?$10$11+&6$2?#3#7???8000$2?$24$26$25$21$18$19$2?#7???8000$1<$1=$1>$1?"%pstring).
Definition kn0 : list kentry := Eval vm_compute in (SegCodec.run (SegCodec.lst SegCodec.sc_kentry) ",15%#10000#13?000!##1460?8,8#7???8000!##146100,4#1'$2#7???7?801080#800000000000&$2#20($2-80#80'$24#69<000#7????????>80&$24#8)##7???7000#100000001000$24##180#&6$24#3#7???8000#3#&6+$24#20#3#7???8000#2<#&6+$24#14#3#7???8000#1($24##180)$2-80#80$24##180'$26#69<000#7??????????0&$26#8)##7???7000#100000001000$26##10#&6$26#3#7???8000#2($26##10)$2-80#80$26##10)$24##180$26##10"%pstring).
Definition ss0 : sym_state := SS 751376 regs0 [] kn0 NX0.
Definition F0 : list SGP.region := [].
Definition F0L : list SR.region := [].
Definition BF : nat := 1000.

Definition BR : list SGP.bfact := [].

Definition XSTEP := SGP.xstep_none.
Definition XSTEP2 := SGP.xstep2_none.
Definition AUTO := SGA.auto RSEGS IT X_CPY X_SET X_LEN RO_LO RO_HI BF STOPS1 ENDS A0 F0.
Definition LOADB := SGP.loadbyte IT BR.
Definition BLOCK := SGP.step1 RSEGS IT X_CPY X_SET X_LEN RO_LO RO_HI BF F0 (SR.SBlock STOPS1).
Set Printing Width 1000000. Set Printing Depth 1000000.

Definition ex1 : list SGA.aitem * (Z * sym_state) := Eval vm_compute in (SegCodec.run (SegCodec.sc_pair (SegCodec.lst SegCodec.sc_aitem) (SegCodec.sc_pair SegCodec.sc_Z SegCodec.sc_sstate)) ",#5;#;7710,20#$1+$2-80$3$4$5$6$7$2+$2-80$22$23$<$=$>$?$10$11+&6$2?#3#7???8000$2?$24$26$25$21$18$19$2?#7???8000$1<$1=$1>$1?,,15%#10000#13?000!##1460?8,8#7???8000!##146100,4#1'$2#7???7?801080#800000000000&$2#20($2-80#80'$24#69<000#7????????>80&$24#8)##7???7000#100000001000$24##180#&6$24#3#7???8000#3#&6+$24#20#3#7???8000#2<#&6+$24#14#3#7???8000#1($24##180)$2-80#80$24##180'$26#69<000#7??????????0&$26#8)##7???7000#100000001000$26##10#&6$26#3#7???8000#2($26##10)$2-80#80$26##10)$24##180$26##10,48!"%pstring).
Definition s1 : sym_state := snd (snd ex1).

Definition arms2 := Eval vm_compute in (match SGP.branch_probe IT s1 with Some e => SGP.case_arms s1 e 0 | None => None end).
Definition f2 : sym_state := match arms2 with Some (Some s, _) => s | _ => s1 end.
Definition t2 : sym_state := match arms2 with Some (_, Some s) => s | _ => s1 end.

Definition ex3 : list SGA.aitem * (Z * sym_state) := Eval vm_compute in (SegCodec.run (SegCodec.sc_pair (SegCodec.lst SegCodec.sc_aitem) (SegCodec.sc_pair SegCodec.sc_Z SegCodec.sc_sstate)) ",1!!,4#;9<;4#:?=:8#;9<;4#:?=:8#5=#;9<;4,20##;7720+$2-80$3$4$5$6$7$2+$2-80$22$21$<$=$>$?$10$11+&6$2?#3#7???8000$2?$24$26$25$21$22$19$2?#7???8000$1<$1=$1>$1?,,16'&4&1$23$21#1#1#1%#10000#13?000!##1460?8,8#7???8000!##146100,4#1'$2#7???7?801080#800000000000&$2#20($2-80#80'$24#69<000#7????????>80&$24#8)##7???7000#100000001000$24##180#&6$24#3#7???8000#3#&6+$24#20#3#7???8000#2<#&6+$24#14#3#7???8000#1($24##180)$2-80#80$24##180'$26#69<000#7??????????0&$26#8)##7???7000#100000001000$26##10#&6$26#3#7???8000#2($26##10)$2-80#80$26##10)$24##180$26##10,48!"%pstring).
Definition s3 : sym_state := snd (snd ex3).

Definition ex4 : list SGA.aitem * (Z * sym_state) := Eval vm_compute in (SegCodec.run (SegCodec.sc_pair (SegCodec.lst SegCodec.sc_aitem) (SegCodec.sc_pair SegCodec.sc_Z SegCodec.sc_sstate)) ",1!!,4#;9<;4#:?=:8#;9<;4#:?=:8#5=#:?=:8,20##;80?<+$2-80$3$4$5$6$7$2+$2-80$26#1$<$=$>$?$10$11+&6$2?#3#7???8000$2?$24$26$25$21$18$19$2?#7???8000$1<$1=$1>$1?,,16'&4&1$23$21#1##%#10000#13?000!##1460?8,8#7???8000!##146100,4#1'$2#7???7?801080#800000000000&$2#20($2-80#80'$24#69<000#7????????>80&$24#8)##7???7000#100000001000$24##180#&6$24#3#7???8000#3#&6+$24#20#3#7???8000#2<#&6+$24#14#3#7???8000#1($24##180)$2-80#80$24##180'$26#69<000#7??????????0&$26#8)##7???7000#100000001000$26##10#&6$26#3#7???8000#2($26##10)$2-80#80$26##10)$24##180$26##10,48!"%pstring).
Definition s4 : sym_state := snd (snd ex4).

Definition plan : SGP.splan := SGA.mkplan (fst ex1) (SGP.PBranch (SGA.mkplan (fst ex3) (SGP.PEnd 0)) (SGA.mkplan (fst ex4) (SGP.PEnd 1))).
Definition in_foot (b : expr) (k : Z) (w : Z) : bool :=
  existsb (fun r : SR.region => let '(rb, rlo, rlen) := r in (expr_eqb rb b && Z.leb rlo k && Z.leb (k + w) (rlo + rlen))%bool) F0L.
Definition in_kn0 (K : kentry) : bool := existsb (APC.kentry_eqb K) kn0.
Definition SPV : nat := 0%nat.
Definition live (spoff : Z) (b : expr) (k : Z) : bool := (negb (expr_eqb b (EVar SPV)) || Z.leb spoff k)%bool.

Definition cells_of (sF : sym_state) (spoff : Z) : list kentry :=
  List.filter (fun K => match K with
     | KWord (SA b k) w _ => live spoff b k && (in_foot b k (Z.of_nat w) || negb (in_kn0 K))
     | KZero (SA b k) (ELit n) | KFill (SA b k) (ELit n) _ | KBlob (SA b k) (ELit n) _ => live spoff b k && (in_foot b k n || negb (in_kn0 K))
     | KZero (SA b k) _ | KFill (SA b k) _ _ | KBlob (SA b k) _ _ => live spoff b k && (in_foot b k 1 || negb (in_kn0 K))
     | KUnk (SA b k) (ELit n) => live spoff b k && (in_foot b k n || negb (in_kn0 K))
     | KRange _ _ _ | KAlign _ _ => negb (in_kn0 K)
     | _ => false end)%bool (s_know sF).
Definition spoff_of (sF : sym_state) : Z := match nth 2 (s_regs sF) (ELit 0) with EAlu _ (EVar v) (ELit k) => if Nat.eqb v SPV then k else 0 | _ => 0 end.

Definition regs_out0 : list expr := Eval vm_compute in (s_regs s3).
Definition exit_sp_off0 : Z := Eval vm_compute in (spoff_of s3).
Definition cells0 : list kentry := Eval vm_compute in (cells_of s3 exit_sp_off0).
Definition nfresh0 : nat := Eval vm_compute in (s_next s3 - NX0)%nat.
Definition exit_pc0 : Z := Eval vm_compute in (s_pc s3).
Definition ps0 : SR.post_spec := SR.PS 761012 (map (fun i => (i, nth i regs_out0 (ELit 0))) (seq 1 31)) F0L cells0.

Definition regs_out1 : list expr := Eval vm_compute in (s_regs s4).
Definition exit_sp_off1 : Z := Eval vm_compute in (spoff_of s4).
Definition cells1 : list kentry := Eval vm_compute in (cells_of s4 exit_sp_off1).
Definition nfresh1 : nat := Eval vm_compute in (s_next s4 - NX0)%nat.
Definition exit_pc1 : Z := Eval vm_compute in (s_pc s4).
Definition ps1 : SR.post_spec := SR.PS 720296 (map (fun i => (i, nth i regs_out1 (ELit 0))) (seq 1 31)) F0L cells1.

Definition SXALL : list sym_state := [].
Definition mkps (st : sym_state) : SR.post_spec :=
  SR.PS (s_pc st) (map (fun i => (i, nth i (s_regs st) (ELit 0))) (seq 1 31)) F0L (cells_of st (spoff_of st)).
Definition PSS : list SR.post_spec := [ps0; ps1] ++ map mkps SXALL.
Definition ps := ps0. Definition regs_out := regs_out0. Definition cells := cells0. Definition nfresh := nfresh0.

Lemma cert : SGP.cert_ok RSEGS BndT_Eb_000S9.SegItab_Eb_2120cf.IT X_CPY X_SET X_LEN RO_LO RO_HI BF A0 NX0 BR XSTEP SGP.xstep2_none F0 PSS plan 751376 regs0 kn0 = true.
Proof. apply SegPlanFast.SGF.cert_of_fast. vm_cast_no_check (@eq_refl bool true). Qed.

Definition seg_sound_ax := as0_plan_sound_it BndT_Eb_000S9.SegItab_Eb_2120cf.IT BndT_Eb_000S9.SegItab_Eb_2120cf.IT_sound BF NX0 BR XSTEP F0 PSS plan 751376 regs0 kn0 cert (SGP.xstep_none_ok RSEGS NX0 BR F0).
End LibSegEb_brvSF.

Module LibSegEb_brvSG0.
Import ListNotations. Import AX2. Import AX2B.
Open Scope Z_scope.
Unset Lia Cache.
Abbreviation RSEGS := AsanUbsan.M.loaded_segments.
Definition ITR : list (Z * nat) := BndT_Eb_000S9.SegItab_Eb_2120cf.ITR.
Definition IT : itab := BndT_Eb_000S9.SegItab_Eb_2120cf.IT.
Definition ENDS : list Z := [763636].
Definition STOPS1 : list Z := [763636] ++ ENDS.
Definition NX0 : nat := 72.
Definition v0 (k : Z) : expr := EAlu Instr.ALU_ADD (EVar 0) (ELit k).
Definition L : expr := EVar 4.
Definition regs0 : list expr := Eval vm_compute in (SegCodec.run (SegCodec.lst SegCodec.sc_E) ",20#$1+$2-80$3$4$5$6$7$2+$2-80$21$;$<$=$>$?$10$11+&6$2?#3#7???8000$2?$24$26$25$17$18$19$2?#7???8000$1<$1=$1>$1?"%pstring).
Definition kn0 : list kentry := Eval vm_compute in (SegCodec.run (SegCodec.lst SegCodec.sc_kentry) ",16%#10000#13?000!##1460?8,8#7???8000!##146100,4#1'$2#7???7?801080#800000000000&$2#20($2-80#80'$24#69<000#7????????>80&$24#8)##7???7000#100000001000$24##180#&6$24#3#7???8000#3#&6+$24#20#3#7???8000#2<#&6+$24#14#3#7???8000#1($24##180)$2-80#80$24##180'$26#69<000#7??????????0&$26#8)##7???7000#100000001000$26##10#&6$26#3#7???8000#2($26##10)$2-80#80$26##10)$24##180$26##10!$26#,4#"%pstring).
Definition ss0 : sym_state := SS 751332 regs0 [] kn0 NX0.
Definition F0 : list SGP.region := [].
Definition F0L : list SR.region := [].
Definition BF : nat := 1000.

Definition BR : list SGP.bfact := [].

Definition XSTEP := SGP.xstep_none.
Definition XSTEP2 := SGP.xstep2_none.
Definition AUTO := SGA.auto RSEGS IT X_CPY X_SET X_LEN RO_LO RO_HI BF STOPS1 ENDS A0 F0.
Definition LOADB := SGP.loadbyte IT BR.
Definition BLOCK := SGP.step1 RSEGS IT X_CPY X_SET X_LEN RO_LO RO_HI BF F0 (SR.SBlock STOPS1).
Set Printing Width 1000000. Set Printing Depth 1000000.

Definition ex1 : list SGA.aitem * (Z * sym_state) := Eval vm_compute in (SegCodec.run (SegCodec.sc_pair (SegCodec.lst SegCodec.sc_aitem) (SegCodec.sc_pair SegCodec.sc_Z SegCodec.sc_sstate)) ",1!!,2#;:6?4#;:6?4#5=#;:6?4,20##;7710+$2-80$3$4$5$6$7$2+$2-80+$24#18$21+$24#150$=$>$?$10$11+&6$2?#3#7???8000$2?$24$26$25$21$18$19$2?#7???8000$1<$1=$1>$1?,,16%#10000#13?000!##1460?8,8#7???8000!##146100,4#1'$2#7???7?801080#800000000000&$2#20($2-80#80'$24#69<000#7????????>80&$24#8)##7???7000#100000001000$24##180#&6$24#3#7???8000#3#&6+$24#20#3#7???8000#2<#&6+$24#14#3#7???8000#1($24##180)$2-80#80$24##180'$26#69<000#7??????????0&$26#8)##7???7000#100000001000$26##10#&6$26#3#7???8000#2($26##10)$2-80#80$26##10)$24##180$26##10!$26#,4#,48!"%pstring).
Definition s1 : sym_state := snd (snd ex1).

Definition plan : SGP.splan := SGA.mkplan (fst ex1) (SGP.PEnd 0).
Definition in_foot (b : expr) (k : Z) (w : Z) : bool :=
  existsb (fun r : SR.region => let '(rb, rlo, rlen) := r in (expr_eqb rb b && Z.leb rlo k && Z.leb (k + w) (rlo + rlen))%bool) F0L.
Definition in_kn0 (K : kentry) : bool := existsb (APC.kentry_eqb K) kn0.
Definition SPV : nat := 0%nat.
Definition live (spoff : Z) (b : expr) (k : Z) : bool := (negb (expr_eqb b (EVar SPV)) || Z.leb spoff k)%bool.

Definition cells_of (sF : sym_state) (spoff : Z) : list kentry :=
  List.filter (fun K => match K with
     | KWord (SA b k) w _ => live spoff b k && (in_foot b k (Z.of_nat w) || negb (in_kn0 K))
     | KZero (SA b k) (ELit n) | KFill (SA b k) (ELit n) _ | KBlob (SA b k) (ELit n) _ => live spoff b k && (in_foot b k n || negb (in_kn0 K))
     | KZero (SA b k) _ | KFill (SA b k) _ _ | KBlob (SA b k) _ _ => live spoff b k && (in_foot b k 1 || negb (in_kn0 K))
     | KUnk (SA b k) (ELit n) => live spoff b k && (in_foot b k n || negb (in_kn0 K))
     | KRange _ _ _ | KAlign _ _ => negb (in_kn0 K)
     | _ => false end)%bool (s_know sF).
Definition spoff_of (sF : sym_state) : Z := match nth 2 (s_regs sF) (ELit 0) with EAlu _ (EVar v) (ELit k) => if Nat.eqb v SPV then k else 0 | _ => 0 end.

Definition regs_out0 : list expr := Eval vm_compute in (s_regs s1).
Definition exit_sp_off0 : Z := Eval vm_compute in (spoff_of s1).
Definition cells0 : list kentry := Eval vm_compute in (cells_of s1 exit_sp_off0).
Definition nfresh0 : nat := Eval vm_compute in (s_next s1 - NX0)%nat.
Definition exit_pc0 : Z := Eval vm_compute in (s_pc s1).
Definition ps0 : SR.post_spec := SR.PS 763636 (map (fun i => (i, nth i regs_out0 (ELit 0))) (seq 1 31)) F0L cells0.

Definition SXALL : list sym_state := [].
Definition mkps (st : sym_state) : SR.post_spec :=
  SR.PS (s_pc st) (map (fun i => (i, nth i (s_regs st) (ELit 0))) (seq 1 31)) F0L (cells_of st (spoff_of st)).
Definition PSS : list SR.post_spec := [ps0] ++ map mkps SXALL.
Definition ps := ps0. Definition regs_out := regs_out0. Definition cells := cells0. Definition nfresh := nfresh0.

Lemma cert : SGP.cert_ok RSEGS BndT_Eb_000S9.SegItab_Eb_2120cf.IT X_CPY X_SET X_LEN RO_LO RO_HI BF A0 NX0 BR XSTEP SGP.xstep2_none F0 PSS plan 751332 regs0 kn0 = true.
Proof. apply SegPlanFast.SGF.cert_of_fast. vm_cast_no_check (@eq_refl bool true). Qed.

Definition seg_sound_ax := as0_plan_sound_it BndT_Eb_000S9.SegItab_Eb_2120cf.IT BndT_Eb_000S9.SegItab_Eb_2120cf.IT_sound BF NX0 BR XSTEP F0 PSS plan 751332 regs0 kn0 cert (SGP.xstep_none_ok RSEGS NX0 BR F0).
End LibSegEb_brvSG0.

Module LibSegEb_brvSGe.
Import ListNotations. Import AX2. Import AX2B.
Open Scope Z_scope.
Unset Lia Cache.
Abbreviation RSEGS := AsanUbsan.M.loaded_segments.
Definition ITR : list (Z * nat) := BndT_Eb_000S9.SegItab_Eb_2120cf.ITR.
Definition IT : itab := BndT_Eb_000S9.SegItab_Eb_2120cf.IT.
Definition ENDS : list Z := [753496].
Definition STOPS1 : list Z := [753496] ++ ENDS.
Definition NX0 : nat := 72.
Definition v0 (k : Z) : expr := EAlu Instr.ALU_ADD (EVar 0) (ELit k).
Definition L : expr := EVar 4.
Definition regs0 : list expr := Eval vm_compute in (SegCodec.run (SegCodec.lst SegCodec.sc_E) ",20#$1+$2-80$3$4$5$6$7$2+$2-80$21$;$<$=$>$?$10$11+&6$2?#3#7???8000$2?$24$26$25$17$18$19$2?#7???8000$1<$1=$1>$1?"%pstring).
Definition kn0 : list kentry := Eval vm_compute in (SegCodec.run (SegCodec.lst SegCodec.sc_kentry) ",17%#10000#13?000!##1460?8,8#7???8000!##146100,4#1'$2#7???7?801080#800000000000&$2#20($2-80#80'$24#69<000#7????????>80&$24#8)##7???7000#100000001000$24##180#&6$24#3#7???8000#3#&6+$24#20#3#7???8000#2<#&6+$24#14#3#7???8000#1($24##180)$2-80#80$24##180'$26#69<000#7??????????0&$26#8)##7???7000#100000001000$26##10#&6$26#3#7???8000#2($26##10)$2-80#80$26##10)$24##180$26##10!$26#,4$27'$27#1#40"%pstring).
Definition ss0 : sym_state := SS 751332 regs0 [] kn0 NX0.
Definition F0 : list SGP.region := [].
Definition F0L : list SR.region := [].
Definition BF : nat := 1000.

Definition BR : list SGP.bfact := [].

Definition XSTEP := SGP.xstep_none.
Definition XSTEP2 := SGP.xstep2_none.
Definition AUTO := SGA.auto RSEGS IT X_CPY X_SET X_LEN RO_LO RO_HI BF STOPS1 ENDS A0 F0.
Definition LOADB := SGP.loadbyte IT BR.
Definition BLOCK := SGP.step1 RSEGS IT X_CPY X_SET X_LEN RO_LO RO_HI BF F0 (SR.SBlock STOPS1).
Set Printing Width 1000000. Set Printing Depth 1000000.

Definition ex1 : list SGA.aitem * (Z * sym_state) := Eval vm_compute in (SegCodec.run (SegCodec.sc_pair (SegCodec.lst SegCodec.sc_aitem) (SegCodec.sc_pair SegCodec.sc_Z SegCodec.sc_sstate)) ",1!!,2#;7?58#;7?58#5=#;7?58,20#$1+$2-80$3$4$5$6$7$2+$2-80$27#$<$=$>$?$10$11+&6$2?#3#7???8000$2?$24$26$25$21$18$19$2?#7???8000$1<$1=$1>$1?,,17%#10000#13?000!##1460?8,8#7???8000!##146100,4#1'$2#7???7?801080#800000000000&$2#20($2-80#80'$24#69<000#7????????>80&$24#8)##7???7000#100000001000$24##180#&6$24#3#7???8000#3#&6+$24#20#3#7???8000#2<#&6+$24#14#3#7???8000#1($24##180)$2-80#80$24##180'$26#69<000#7??????????0&$26#8)##7???7000#100000001000$26##10#&6$26#3#7???8000#2($26##10)$2-80#80$26##10)$24##180$26##10!$26#,4$27'$27#1#40,48!"%pstring).
Definition s1 : sym_state := snd (snd ex1).

Definition plan : SGP.splan := SGA.mkplan (fst ex1) (SGP.PEnd 0).
Definition in_foot (b : expr) (k : Z) (w : Z) : bool :=
  existsb (fun r : SR.region => let '(rb, rlo, rlen) := r in (expr_eqb rb b && Z.leb rlo k && Z.leb (k + w) (rlo + rlen))%bool) F0L.
Definition in_kn0 (K : kentry) : bool := existsb (APC.kentry_eqb K) kn0.
Definition SPV : nat := 0%nat.
Definition live (spoff : Z) (b : expr) (k : Z) : bool := (negb (expr_eqb b (EVar SPV)) || Z.leb spoff k)%bool.

Definition cells_of (sF : sym_state) (spoff : Z) : list kentry :=
  List.filter (fun K => match K with
     | KWord (SA b k) w _ => live spoff b k && (in_foot b k (Z.of_nat w) || negb (in_kn0 K))
     | KZero (SA b k) (ELit n) | KFill (SA b k) (ELit n) _ | KBlob (SA b k) (ELit n) _ => live spoff b k && (in_foot b k n || negb (in_kn0 K))
     | KZero (SA b k) _ | KFill (SA b k) _ _ | KBlob (SA b k) _ _ => live spoff b k && (in_foot b k 1 || negb (in_kn0 K))
     | KUnk (SA b k) (ELit n) => live spoff b k && (in_foot b k n || negb (in_kn0 K))
     | KRange _ _ _ | KAlign _ _ => negb (in_kn0 K)
     | _ => false end)%bool (s_know sF).
Definition spoff_of (sF : sym_state) : Z := match nth 2 (s_regs sF) (ELit 0) with EAlu _ (EVar v) (ELit k) => if Nat.eqb v SPV then k else 0 | _ => 0 end.

Definition regs_out0 : list expr := Eval vm_compute in (s_regs s1).
Definition exit_sp_off0 : Z := Eval vm_compute in (spoff_of s1).
Definition cells0 : list kentry := Eval vm_compute in (cells_of s1 exit_sp_off0).
Definition nfresh0 : nat := Eval vm_compute in (s_next s1 - NX0)%nat.
Definition exit_pc0 : Z := Eval vm_compute in (s_pc s1).
Definition ps0 : SR.post_spec := SR.PS 753496 (map (fun i => (i, nth i regs_out0 (ELit 0))) (seq 1 31)) F0L cells0.

Definition SXALL : list sym_state := [].
Definition mkps (st : sym_state) : SR.post_spec :=
  SR.PS (s_pc st) (map (fun i => (i, nth i (s_regs st) (ELit 0))) (seq 1 31)) F0L (cells_of st (spoff_of st)).
Definition PSS : list SR.post_spec := [ps0] ++ map mkps SXALL.
Definition ps := ps0. Definition regs_out := regs_out0. Definition cells := cells0. Definition nfresh := nfresh0.

Lemma cert : SGP.cert_ok RSEGS BndT_Eb_000S9.SegItab_Eb_2120cf.IT X_CPY X_SET X_LEN RO_LO RO_HI BF A0 NX0 BR XSTEP SGP.xstep2_none F0 PSS plan 751332 regs0 kn0 = true.
Proof. apply SegPlanFast.SGF.cert_of_fast. vm_cast_no_check (@eq_refl bool true). Qed.

Definition seg_sound_ax := as0_plan_sound_it BndT_Eb_000S9.SegItab_Eb_2120cf.IT BndT_Eb_000S9.SegItab_Eb_2120cf.IT_sound BF NX0 BR XSTEP F0 PSS plan 751332 regs0 kn0 cert (SGP.xstep_none_ok RSEGS NX0 BR F0).
End LibSegEb_brvSGe.

Module LibSegEb_brvSW.
Import ListNotations. Import AX2. Import AX2B.
Open Scope Z_scope.
Unset Lia Cache.
Abbreviation RSEGS := AsanUbsan.M.loaded_segments.
Definition ITR : list (Z * nat) := BndT_Eb_000S9.SegItab_Eb_2120cf.ITR.
Definition IT : itab := BndT_Eb_000S9.SegItab_Eb_2120cf.IT.
Definition ENDS : list Z := [710824; 720296].
Definition STOPS1 : list Z := [710824; 720296] ++ ENDS.
Definition NX0 : nat := 72.
Definition v0 (k : Z) : expr := EAlu Instr.ALU_ADD (EVar 0) (ELit k).
Definition L : expr := EVar 4.
Definition regs0 : list expr := Eval vm_compute in (SegCodec.run (SegCodec.lst SegCodec.sc_E) ",20#$1+$2-80$3$4$5$6$7$2+$2-80$:$27$<$=$>$?$10$11+&6$2?#3#7???8000$2?$24$26$25$21$22$19$2?#7???8000$1<$1=$1>$1?"%pstring).
Definition kn0 : list kentry := Eval vm_compute in (SegCodec.run (SegCodec.lst SegCodec.sc_kentry) ",38%#10000#13?000!##1460?8,8#7???8000!##146100,4#1'$2#7???7?801080#800000000000&$2#20($2-80#80'$24#69<000#7????????>80&$24#8)##7???7000#100000001000$24##180#&6$24#3#7???8000#3#&6+$24#20#3#7???8000#2<#&6+$24#14#3#7???8000#1($24##180)$2-80#80$24##180'$26#69<000#7??????????0&$26#8)##7???7000#100000001000$26##10#&6$26#3#7???8000#2($26##10)$2-80#80$26##10)$24##180$26##10'$2?#69<000#7????????>00&$2?#20,$2?##200($2?##200)##7???7000#100000001000$2?##200(&6$2?#3#7???8000#40!$2?#1?8,8$30'$30#1000#7???????????($30##1)##7???7000#100000001000$30##1)$2?##200$30##1)$2-80#80$2?##200)$2-80#80$30##1)$24##180$2?##200)$24##180$30##1)&6$24#3#7???8000#30&6$2?#3#7???8000#40)$26##10$2?##200)$26##10$30##1)&6$26#3#7???8000#2&6$2?#3#7???8000#40)$2?##200##10000#12?000'$25#69<000#7??????????8&$25#8)##7???7000#100000001000$25##8#&6$25#3#7???8000#1($25##8)$2-80#80$25##8!$25#,8#137=80###8001>?;0#10)$24##180$25##8)$26##10$25##8)$2?##200$25##8)$30##1$25##8)&6$2?#3#7???8000#40&6$25#3#7???8000#1)&6$2?#3#7???8000#40##8001>?;0#10'$27##6"%pstring).
Definition ss0 : sym_state := SS 751392 regs0 [] kn0 NX0.
Definition F0 : list SGP.region := [((EVar 47), (224), ELit 16); ((EAlu Instr.ALU_ADD (EAlu Instr.ALU_SRL (EVar 47) (ELit 3)) (ELit (2147450880))), (28), ELit 2)].
Definition F0L : list SR.region := [((EVar 47), (224), 16); ((EAlu Instr.ALU_ADD (EAlu Instr.ALU_SRL (EVar 47) (ELit 3)) (ELit (2147450880))), (28), 2)].
Definition BF : nat := 1000.

Definition BR : list SGP.bfact := [].

Definition XSTEP := SGP.xstep_none.
Definition XSTEP2 := SGP.xstep2_none.
Definition AUTO := SGA.auto RSEGS IT X_CPY X_SET X_LEN RO_LO RO_HI BF STOPS1 ENDS A0 F0.
Definition LOADB := SGP.loadbyte IT BR.
Definition BLOCK := SGP.step1 RSEGS IT X_CPY X_SET X_LEN RO_LO RO_HI BF F0 (SR.SBlock STOPS1).
Set Printing Width 1000000. Set Printing Depth 1000000.

Definition ex1 : list SGA.aitem * (Z * sym_state) := Eval vm_compute in (SegCodec.run (SegCodec.sc_pair (SegCodec.lst SegCodec.sc_aitem) (SegCodec.sc_pair SegCodec.sc_Z SegCodec.sc_sstate)) ",1!!,4#:=8:8#:?=:8#:=8:8#:?=:8#5;#;7724,20#$1+$2-80$3$4$5$6$7$2+$2-80$:$27$<$=$>$?$10$11+&6$2?#3#7???8000$2?$24$26$25$21$22$19$2?#7???8000$1<$1=$1>$1?,,38%#10000#13?000!##1460?8,8#7???8000!##146100,4#1'$2#7???7?801080#800000000000&$2#20($2-80#80'$24#69<000#7????????>80&$24#8)##7???7000#100000001000$24##180#&6$24#3#7???8000#3#&6+$24#20#3#7???8000#2<#&6+$24#14#3#7???8000#1($24##180)$2-80#80$24##180'$26#69<000#7??????????0&$26#8)##7???7000#100000001000$26##10#&6$26#3#7???8000#2($26##10)$2-80#80$26##10)$24##180$26##10'$2?#69<000#7????????>00&$2?#20,$2?##200($2?##200)##7???7000#100000001000$2?##200(&6$2?#3#7???8000#40!$2?#1?8,8$30'$30#1000#7???????????($30##1)##7???7000#100000001000$30##1)$2?##200$30##1)$2-80#80$2?##200)$2-80#80$30##1)$24##180$2?##200)$24##180$30##1)&6$24#3#7???8000#30&6$2?#3#7???8000#40)$26##10$2?##200)$26##10$30##1)&6$26#3#7???8000#2&6$2?#3#7???8000#40)$2?##200##10000#12?000'$25#69<000#7??????????8&$25#8)##7???7000#100000001000$25##8#&6$25#3#7???8000#1($25##8)$2-80#80$25##8!$25#,8#137=80###8001>?;0#10)$24##180$25##8)$26##10$25##8)$2?##200$25##8)$30##1$25##8)&6$2?#3#7???8000#40&6$25#3#7???8000#1)&6$2?#3#7???8000#40##8001>?;0#10'$27##6,48!"%pstring).
Definition s1 : sym_state := snd (snd ex1).

Definition arms2 := Eval vm_compute in (match SGP.branch_probe IT s1 with Some e => SGP.case_arms s1 e 0 | None => None end).
Definition f2 : sym_state := match arms2 with Some (Some s, _) => s | _ => s1 end.
Definition t2 : sym_state := match arms2 with Some (_, Some s) => s | _ => s1 end.

Definition ex3 : list SGA.aitem * (Z * sym_state) := Eval vm_compute in (SegCodec.run (SegCodec.sc_pair (SegCodec.lst SegCodec.sc_aitem) (SegCodec.sc_pair SegCodec.sc_Z SegCodec.sc_sstate)) ",1!!,4#:=8:8#:?=:8#:=8:8#:?=:8#5=#:=8:8,20##;83:<+$2-80$3$4$5$6$7$2+$2-80$25+$2?#>0#$24$26#:=8:8$10$11+&6$2?#3#7???8000$2?$24$26$25$21$22$19$2?#7???8000$1<$1=$1>$1?,,3>!$2?#>8,8$21!$2?#>0,8$22!&6$2?#3#7???801=,1#!&6$2?#3#7???801<,1#'&4&1$27##1#1#1%#10000#13?000!##1460?8,8#7???8000!##146100,4#1'$2#7???7?801080#800000000000&$2#20($2-80#80'$24#69<000#7????????>80&$24#8)##7???7000#100000001000$24##180#&6$24#3#7???8000#3#&6+$24#20#3#7???8000#2<#&6+$24#14#3#7???8000#1($24##180)$2-80#80$24##180'$26#69<000#7??????????0&$26#8)##7???7000#100000001000$26##10#&6$26#3#7???8000#2($26##10)$2-80#80$26##10)$24##180$26##10'$2?#69<000#7????????>00&$2?#20,$2?##>0,$2?#?0#110($2?##200)##7???7000#100000001000$2?##200(&6$2?#3#7???8000#40!$2?#1?8,8$30'$30#1000#7???????????($30##1)##7???7000#100000001000$30##1)$2?##200$30##1)$2-80#80$2?##200)$2-80#80$30##1)$24##180$2?##200)$24##180$30##1)&6$24#3#7???8000#30&6$2?#3#7???8000#40)$26##10$2?##200)$26##10$30##1)&6$26#3#7???8000#2&6$2?#3#7???8000#40)$2?##200##10000#12?000'$25#69<000#7??????????8&$25#8)##7???7000#100000001000$25##8#&6$25#3#7???8000#1($25##8)$2-80#80$25##8!$25#,8#137=80###8001>?;0#10)$24##180$25##8)$26##10$25##8)$2?##200$25##8)$30##1$25##8)&6$2?#3#7???8000#40&6$25#3#7???8000#1)&6$2?#3#7???8000#40##8001>?;0#10'$27##6,48!"%pstring).
Definition s3 : sym_state := snd (snd ex3).

Definition ex4 : list SGA.aitem * (Z * sym_state) := Eval vm_compute in (SegCodec.run (SegCodec.sc_pair (SegCodec.lst SegCodec.sc_aitem) (SegCodec.sc_pair SegCodec.sc_Z SegCodec.sc_sstate)) ",1!!,4#:=8:8#:?=:8#:=8:8#:?=:8#5=#:?=:8,20##;7734+$2-80$3$4$5$6$7$2+$2-80$26#7$<$=$>$?$10$11+&6$2?#3#7???8000$2?$24$26$25$21$22$19$2?#7???8000$1<$1=$1>$1?,,39'&4&1$27##1##%#10000#13?000!##1460?8,8#7???8000!##146100,4#1'$2#7???7?801080#800000000000&$2#20($2-80#80'$24#69<000#7????????>80&$24#8)##7???7000#100000001000$24##180#&6$24#3#7???8000#3#&6+$24#20#3#7???8000#2<#&6+$24#14#3#7???8000#1($24##180)$2-80#80$24##180'$26#69<000#7??????????0&$26#8)##7???7000#100000001000$26##10#&6$26#3#7???8000#2($26##10)$2-80#80$26##10)$24##180$26##10'$2?#69<000#7????????>00&$2?#20,$2?##200($2?##200)##7???7000#100000001000$2?##200(&6$2?#3#7???8000#40!$2?#1?8,8$30'$30#1000#7???????????($30##1)##7???7000#100000001000$30##1)$2?##200$30##1)$2-80#80$2?##200)$2-80#80$30##1)$24##180$2?##200)$24##180$30##1)&6$24#3#7???8000#30&6$2?#3#7???8000#40)$26##10$2?##200)$26##10$30##1)&6$26#3#7???8000#2&6$2?#3#7???8000#40)$2?##200##10000#12?000'$25#69<000#7??????????8&$25#8)##7???7000#100000001000$25##8#&6$25#3#7???8000#1($25##8)$2-80#80$25##8!$25#,8#137=80###8001>?;0#10)$24##180$25##8)$26##10$25##8)$2?##200$25##8)$30##1$25##8)&6$2?#3#7???8000#40&6$25#3#7???8000#1)&6$2?#3#7???8000#40##8001>?;0#10'$27##6,48!"%pstring).
Definition s4 : sym_state := snd (snd ex4).

Definition plan : SGP.splan := SGA.mkplan (fst ex1) (SGP.PBranch (SGA.mkplan (fst ex3) (SGP.PEnd 0)) (SGA.mkplan (fst ex4) (SGP.PEnd 1))).
Definition in_foot (b : expr) (k : Z) (w : Z) : bool :=
  existsb (fun r : SR.region => let '(rb, rlo, rlen) := r in (expr_eqb rb b && Z.leb rlo k && Z.leb (k + w) (rlo + rlen))%bool) F0L.
Definition in_kn0 (K : kentry) : bool := existsb (APC.kentry_eqb K) kn0.
Definition SPV : nat := 0%nat.
Definition live (spoff : Z) (b : expr) (k : Z) : bool := (negb (expr_eqb b (EVar SPV)) || Z.leb spoff k)%bool.

Definition cells_of (sF : sym_state) (spoff : Z) : list kentry :=
  List.filter (fun K => match K with
     | KWord (SA b k) w _ => live spoff b k && (in_foot b k (Z.of_nat w) || negb (in_kn0 K))
     | KZero (SA b k) (ELit n) | KFill (SA b k) (ELit n) _ | KBlob (SA b k) (ELit n) _ => live spoff b k && (in_foot b k n || negb (in_kn0 K))
     | KZero (SA b k) _ | KFill (SA b k) _ _ | KBlob (SA b k) _ _ => live spoff b k && (in_foot b k 1 || negb (in_kn0 K))
     | KUnk (SA b k) (ELit n) => live spoff b k && (in_foot b k n || negb (in_kn0 K))
     | KRange _ _ _ | KAlign _ _ => negb (in_kn0 K)
     | _ => false end)%bool (s_know sF).
Definition spoff_of (sF : sym_state) : Z := match nth 2 (s_regs sF) (ELit 0) with EAlu _ (EVar v) (ELit k) => if Nat.eqb v SPV then k else 0 | _ => 0 end.

Definition regs_out0 : list expr := Eval vm_compute in (s_regs s3).
Definition exit_sp_off0 : Z := Eval vm_compute in (spoff_of s3).
Definition cells0 : list kentry := Eval vm_compute in (cells_of s3 exit_sp_off0).
Definition nfresh0 : nat := Eval vm_compute in (s_next s3 - NX0)%nat.
Definition exit_pc0 : Z := Eval vm_compute in (s_pc s3).
Definition ps0 : SR.post_spec := SR.PS 710824 (map (fun i => (i, nth i regs_out0 (ELit 0))) (seq 1 31)) F0L cells0.

Definition regs_out1 : list expr := Eval vm_compute in (s_regs s4).
Definition exit_sp_off1 : Z := Eval vm_compute in (spoff_of s4).
Definition cells1 : list kentry := Eval vm_compute in (cells_of s4 exit_sp_off1).
Definition nfresh1 : nat := Eval vm_compute in (s_next s4 - NX0)%nat.
Definition exit_pc1 : Z := Eval vm_compute in (s_pc s4).
Definition ps1 : SR.post_spec := SR.PS 720296 (map (fun i => (i, nth i regs_out1 (ELit 0))) (seq 1 31)) F0L cells1.

Definition SXALL : list sym_state := [].
Definition mkps (st : sym_state) : SR.post_spec :=
  SR.PS (s_pc st) (map (fun i => (i, nth i (s_regs st) (ELit 0))) (seq 1 31)) F0L (cells_of st (spoff_of st)).
Definition PSS : list SR.post_spec := [ps0; ps1] ++ map mkps SXALL.
Definition ps := ps0. Definition regs_out := regs_out0. Definition cells := cells0. Definition nfresh := nfresh0.

Lemma cert : SGP.cert_ok RSEGS BndT_Eb_000S9.SegItab_Eb_2120cf.IT X_CPY X_SET X_LEN RO_LO RO_HI BF A0 NX0 BR XSTEP SGP.xstep2_none F0 PSS plan 751392 regs0 kn0 = true.
Proof. apply SegPlanFast.SGF.cert_of_fast. vm_cast_no_check (@eq_refl bool true). Qed.

Definition seg_sound_ax := as0_plan_sound_it BndT_Eb_000S9.SegItab_Eb_2120cf.IT BndT_Eb_000S9.SegItab_Eb_2120cf.IT_sound BF NX0 BR XSTEP F0 PSS plan 751392 regs0 kn0 cert (SGP.xstep_none_ok RSEGS NX0 BR F0).
End LibSegEb_brvSW.

Module LibSegEb_brvTA.
Import ListNotations. Import AX2. Import AX2B.
Open Scope Z_scope.
Unset Lia Cache.
Abbreviation RSEGS := AsanUbsan.M.loaded_segments.
Definition ITR : list (Z * nat) := BndT_Eb_000S9.SegItab_Eb_2120cf.ITR.
Definition IT : itab := BndT_Eb_000S9.SegItab_Eb_2120cf.IT.
Definition ENDS : list Z := [764808].
Definition STOPS1 : list Z := [764808] ++ ENDS.
Definition NX0 : nat := 72.
Definition v0 (k : Z) : expr := EAlu Instr.ALU_ADD (EVar 0) (ELit k).
Definition L : expr := EVar 4.
Definition regs0 : list expr := Eval vm_compute in (SegCodec.run (SegCodec.lst SegCodec.sc_E) ",20#$1+$2-80$3$4$5$6$7$2+$2-80$:$;#63$=$>$?$10$11+&6$2?#3#7???8000$2?$24$26$25#5;$18$19$2?#7???8000$1<$1=$1>$1?"%pstring).
Definition kn0 : list kentry := Eval vm_compute in (SegCodec.run (SegCodec.lst SegCodec.sc_kentry) ",15%#10000#13?000!##1460?8,8#7???8000!##146100,4#1'$2#7???7?801080#800000000000&$2#20($2-80#80'$24#69<000#7????????>80&$24#8)##7???7000#100000001000$24##180#&6$24#3#7???8000#3#&6+$24#20#3#7???8000#2<#&6+$24#14#3#7???8000#1($24##180)$2-80#80$24##180'$26#69<000#7??????????0&$26#8)##7???7000#100000001000$26##10#&6$26#3#7???8000#2($26##10)$2-80#80$26##10)$24##180$26##10"%pstring).
Definition ss0 : sym_state := SS 750924 regs0 [] kn0 NX0.
Definition F0 : list SGP.region := [].
Definition F0L : list SR.region := [].
Definition BF : nat := 1000.

Definition BR : list SGP.bfact := [].

Definition XSTEP := SGP.xstep_none.
Definition XSTEP2 := SGP.xstep2_none.
Definition AUTO := SGA.auto RSEGS IT X_CPY X_SET X_LEN RO_LO RO_HI BF STOPS1 ENDS A0 F0.
Definition LOADB := SGP.loadbyte IT BR.
Definition BLOCK := SGP.step1 RSEGS IT X_CPY X_SET X_LEN RO_LO RO_HI BF F0 (SR.SBlock STOPS1).
Set Printing Width 1000000. Set Printing Depth 1000000.

Definition ex1 : list SGA.aitem * (Z * sym_state) := Eval vm_compute in (SegCodec.run (SegCodec.sc_pair (SegCodec.lst SegCodec.sc_aitem) (SegCodec.sc_pair SegCodec.sc_Z SegCodec.sc_sstate)) ",1!!,2#;:;88#;:;88#5=#;:;88,20##;7;:8+$2-80$3$4$5$6$7$2+$2-80$24$25$26$=$>$?$10$11+&6$2?#3#7???8000$2?$24$26$25#5;$18$19$2?#7???8000$1<$1=$1>$1?,,15%#10000#13?000!##1460?8,8#7???8000!##146100,4#1'$2#7???7?801080#800000000000&$2#20($2-80#80'$24#69<000#7????????>80&$24#8)##7???7000#100000001000$24##180#&6$24#3#7???8000#3#&6+$24#20#3#7???8000#2<#&6+$24#14#3#7???8000#1($24##180)$2-80#80$24##180'$26#69<000#7??????????0&$26#8)##7???7000#100000001000$26##10#&6$26#3#7???8000#2($26##10)$2-80#80$26##10)$24##180$26##10,48!"%pstring).
Definition s1 : sym_state := snd (snd ex1).

Definition plan : SGP.splan := SGA.mkplan (fst ex1) (SGP.PEnd 0).
Definition in_foot (b : expr) (k : Z) (w : Z) : bool :=
  existsb (fun r : SR.region => let '(rb, rlo, rlen) := r in (expr_eqb rb b && Z.leb rlo k && Z.leb (k + w) (rlo + rlen))%bool) F0L.
Definition in_kn0 (K : kentry) : bool := existsb (APC.kentry_eqb K) kn0.
Definition SPV : nat := 0%nat.
Definition live (spoff : Z) (b : expr) (k : Z) : bool := (negb (expr_eqb b (EVar SPV)) || Z.leb spoff k)%bool.

Definition cells_of (sF : sym_state) (spoff : Z) : list kentry :=
  List.filter (fun K => match K with
     | KWord (SA b k) w _ => live spoff b k && (in_foot b k (Z.of_nat w) || negb (in_kn0 K))
     | KZero (SA b k) (ELit n) | KFill (SA b k) (ELit n) _ | KBlob (SA b k) (ELit n) _ => live spoff b k && (in_foot b k n || negb (in_kn0 K))
     | KZero (SA b k) _ | KFill (SA b k) _ _ | KBlob (SA b k) _ _ => live spoff b k && (in_foot b k 1 || negb (in_kn0 K))
     | KUnk (SA b k) (ELit n) => live spoff b k && (in_foot b k n || negb (in_kn0 K))
     | KRange _ _ _ | KAlign _ _ => negb (in_kn0 K)
     | _ => false end)%bool (s_know sF).
Definition spoff_of (sF : sym_state) : Z := match nth 2 (s_regs sF) (ELit 0) with EAlu _ (EVar v) (ELit k) => if Nat.eqb v SPV then k else 0 | _ => 0 end.

Definition regs_out0 : list expr := Eval vm_compute in (s_regs s1).
Definition exit_sp_off0 : Z := Eval vm_compute in (spoff_of s1).
Definition cells0 : list kentry := Eval vm_compute in (cells_of s1 exit_sp_off0).
Definition nfresh0 : nat := Eval vm_compute in (s_next s1 - NX0)%nat.
Definition exit_pc0 : Z := Eval vm_compute in (s_pc s1).
Definition ps0 : SR.post_spec := SR.PS 764808 (map (fun i => (i, nth i regs_out0 (ELit 0))) (seq 1 31)) F0L cells0.

Definition SXALL : list sym_state := [].
Definition mkps (st : sym_state) : SR.post_spec :=
  SR.PS (s_pc st) (map (fun i => (i, nth i (s_regs st) (ELit 0))) (seq 1 31)) F0L (cells_of st (spoff_of st)).
Definition PSS : list SR.post_spec := [ps0] ++ map mkps SXALL.
Definition ps := ps0. Definition regs_out := regs_out0. Definition cells := cells0. Definition nfresh := nfresh0.

Lemma cert : SGP.cert_ok RSEGS BndT_Eb_000S9.SegItab_Eb_2120cf.IT X_CPY X_SET X_LEN RO_LO RO_HI BF A0 NX0 BR XSTEP SGP.xstep2_none F0 PSS plan 750924 regs0 kn0 = true.
Proof. apply SegPlanFast.SGF.cert_of_fast. vm_cast_no_check (@eq_refl bool true). Qed.

Definition seg_sound_ax := as0_plan_sound_it BndT_Eb_000S9.SegItab_Eb_2120cf.IT BndT_Eb_000S9.SegItab_Eb_2120cf.IT_sound BF NX0 BR XSTEP F0 PSS plan 750924 regs0 kn0 cert (SGP.xstep_none_ok RSEGS NX0 BR F0).
End LibSegEb_brvTA.

Module LibSegEb_brvTC.
Import ListNotations. Import AX2. Import AX2B.
Open Scope Z_scope.
Unset Lia Cache.
Abbreviation RSEGS := AsanUbsan.M.loaded_segments.
Definition ITR : list (Z * nat) := BndT_Eb_000S9.SegItab_Eb_2120cf.ITR.
Definition IT : itab := BndT_Eb_000S9.SegItab_Eb_2120cf.IT.
Definition ENDS : list Z := [758088].
Definition STOPS1 : list Z := [758088] ++ ENDS.
Definition NX0 : nat := 72.
Definition v0 (k : Z) : expr := EAlu Instr.ALU_ADD (EVar 0) (ELit k).
Definition L : expr := EVar 4.
Definition regs0 : list expr := Eval vm_compute in (SegCodec.run (SegCodec.lst SegCodec.sc_E) ",20#$1+$2-80$3$4$5$6$7$2+$2-80$:$;#63$=$>$?$10$11+&6$2?#3#7???8000$2?$24$26$25#43$18$19$2?#7???8000$1<$1=$1>$1?"%pstring).
Definition kn0 : list kentry := Eval vm_compute in (SegCodec.run (SegCodec.lst SegCodec.sc_kentry) ",29%#10000#13?000!##1460?8,8#7???8000!##146100,4#1'$2#7???7?801080#800000000000&$2#20($2-80#80'$24#69<000#7????????>80&$24#8)##7???7000#100000001000$24##180#&6$24#3#7???8000#3#&6+$24#20#3#7???8000#2<#&6+$24#14#3#7???8000#1($24##180)$2-80#80$24##180'$26#69<000#7??????????0&$26#8)##7???7000#100000001000$26##10#&6$26#3#7???8000#2($26##10)$2-80#80$26##10)$24##180$26##10'$2?#69<000#7????????>00&$2?#20,$2?##200($2?##200)##7???7000#100000001000$2?##200(&6$2?#3#7???8000#40!$2?#1?8,8$30'$30#1000#7???????????($30##1)##7???7000#100000001000$30##1)$2?##200$30##1)$2-80#80$2?##200)$2-80#80$30##1)$24##180$2?##200)$24##180$30##1)&6$24#3#7???8000#30&6$2?#3#7???8000#40)$26##10$2?##200)$26##10$30##1)&6$26#3#7???8000#2&6$2?#3#7???8000#40)$2?##200##10000#12?000"%pstring).
Definition ss0 : sym_state := SS 750924 regs0 [] kn0 NX0.
Definition F0 : list SGP.region := [((EAlu Instr.ALU_ADD (EAlu Instr.ALU_SRL (EVar 47) (ELit 3)) (ELit (2147450880))), (22), ELit 1); ((EVar 47), (176), ELit 1)].
Definition F0L : list SR.region := [((EAlu Instr.ALU_ADD (EAlu Instr.ALU_SRL (EVar 47) (ELit 3)) (ELit (2147450880))), (22), 1); ((EVar 47), (176), 1)].
Definition BF : nat := 1000.

Definition BR : list SGP.bfact := [].

Definition XSTEP := SGP.xstep_none.
Definition XSTEP2 := SGP.xstep2_none.
Definition AUTO := SGA.auto RSEGS IT X_CPY X_SET X_LEN RO_LO RO_HI BF STOPS1 ENDS A0 F0.
Definition LOADB := SGP.loadbyte IT BR.
Definition BLOCK := SGP.step1 RSEGS IT X_CPY X_SET X_LEN RO_LO RO_HI BF F0 (SR.SBlock STOPS1).
Set Printing Width 1000000. Set Printing Depth 1000000.

Definition ex1 : list SGA.aitem * (Z * sym_state) := Eval vm_compute in (SegCodec.run (SegCodec.sc_pair (SegCodec.lst SegCodec.sc_aitem) (SegCodec.sc_pair SegCodec.sc_Z SegCodec.sc_sstate)) ",1!!,2#;9148#;9148#5=#;9148,20##;7598+$2-80$3$4$5$6$7$2+$2-80+$24#18+$2?#;0#1$=$>$?$10$11+&6$2?#3#7???8000$2?$24$26$25+$2?#;0#1$19$2?#7???8000$1<$1=$1>$1?,,2<!$2?#;0,1#!&6$2?#3#7???8016,1#1%#10000#13?000!##1460?8,8#7???8000!##146100,4#1'$2#7???7?801080#800000000000&$2#20($2-80#80'$24#69<000#7????????>80&$24#8)##7???7000#100000001000$24##180#&6$24#3#7???8000#3#&6+$24#20#3#7???8000#2<#&6+$24#14#3#7???8000#1($24##180)$2-80#80$24##180'$26#69<000#7??????????0&$26#8)##7???7000#100000001000$26##10#&6$26#3#7???8000#2($26##10)$2-80#80$26##10)$24##180$26##10'$2?#69<000#7????????>00&$2?#20,$2?##;0,$2?#;1#14?($2?##200)##7???7000#100000001000$2?##200(&6$2?#3#7???8000#40!$2?#1?8,8$30'$30#1000#7???????????($30##1)##7???7000#100000001000$30##1)$2?##200$30##1)$2-80#80$2?##200)$2-80#80$30##1)$24##180$2?##200)$24##180$30##1)&6$24#3#7???8000#30&6$2?#3#7???8000#40)$26##10$2?##200)$26##10$30##1)&6$26#3#7???8000#2&6$2?#3#7???8000#40)$2?##200##10000#12?000,48!"%pstring).
Definition s1 : sym_state := snd (snd ex1).

Definition plan : SGP.splan := SGA.mkplan (fst ex1) (SGP.PEnd 0).
Definition in_foot (b : expr) (k : Z) (w : Z) : bool :=
  existsb (fun r : SR.region => let '(rb, rlo, rlen) := r in (expr_eqb rb b && Z.leb rlo k && Z.leb (k + w) (rlo + rlen))%bool) F0L.
Definition in_kn0 (K : kentry) : bool := existsb (APC.kentry_eqb K) kn0.
Definition SPV : nat := 0%nat.
Definition live (spoff : Z) (b : expr) (k : Z) : bool := (negb (expr_eqb b (EVar SPV)) || Z.leb spoff k)%bool.

Definition cells_of (sF : sym_state) (spoff : Z) : list kentry :=
  List.filter (fun K => match K with
     | KWord (SA b k) w _ => live spoff b k && (in_foot b k (Z.of_nat w) || negb (in_kn0 K))
     | KZero (SA b k) (ELit n) | KFill (SA b k) (ELit n) _ | KBlob (SA b k) (ELit n) _ => live spoff b k && (in_foot b k n || negb (in_kn0 K))
     | KZero (SA b k) _ | KFill (SA b k) _ _ | KBlob (SA b k) _ _ => live spoff b k && (in_foot b k 1 || negb (in_kn0 K))
     | KUnk (SA b k) (ELit n) => live spoff b k && (in_foot b k n || negb (in_kn0 K))
     | KRange _ _ _ | KAlign _ _ => negb (in_kn0 K)
     | _ => false end)%bool (s_know sF).
Definition spoff_of (sF : sym_state) : Z := match nth 2 (s_regs sF) (ELit 0) with EAlu _ (EVar v) (ELit k) => if Nat.eqb v SPV then k else 0 | _ => 0 end.

Definition regs_out0 : list expr := Eval vm_compute in (s_regs s1).
Definition exit_sp_off0 : Z := Eval vm_compute in (spoff_of s1).
Definition cells0 : list kentry := Eval vm_compute in (cells_of s1 exit_sp_off0).
Definition nfresh0 : nat := Eval vm_compute in (s_next s1 - NX0)%nat.
Definition exit_pc0 : Z := Eval vm_compute in (s_pc s1).
Definition ps0 : SR.post_spec := SR.PS 758088 (map (fun i => (i, nth i regs_out0 (ELit 0))) (seq 1 31)) F0L cells0.

Definition SXALL : list sym_state := [].
Definition mkps (st : sym_state) : SR.post_spec :=
  SR.PS (s_pc st) (map (fun i => (i, nth i (s_regs st) (ELit 0))) (seq 1 31)) F0L (cells_of st (spoff_of st)).
Definition PSS : list SR.post_spec := [ps0] ++ map mkps SXALL.
Definition ps := ps0. Definition regs_out := regs_out0. Definition cells := cells0. Definition nfresh := nfresh0.

Lemma cert : SGP.cert_ok RSEGS BndT_Eb_000S9.SegItab_Eb_2120cf.IT X_CPY X_SET X_LEN RO_LO RO_HI BF A0 NX0 BR XSTEP SGP.xstep2_none F0 PSS plan 750924 regs0 kn0 = true.
Proof. apply SegPlanFast.SGF.cert_of_fast. vm_cast_no_check (@eq_refl bool true). Qed.

Definition seg_sound_ax := as0_plan_sound_it BndT_Eb_000S9.SegItab_Eb_2120cf.IT BndT_Eb_000S9.SegItab_Eb_2120cf.IT_sound BF NX0 BR XSTEP F0 PSS plan 750924 regs0 kn0 cert (SGP.xstep_none_ok RSEGS NX0 BR F0).
End LibSegEb_brvTC.

Module LibSegEb_brvTD.
Import ListNotations. Import AX2. Import AX2B.
Open Scope Z_scope.
Unset Lia Cache.
Abbreviation RSEGS := AsanUbsan.M.loaded_segments.
Definition ITR : list (Z * nat) := BndT_Eb_000S9.SegItab_Eb_2120cf.ITR.
Definition IT : itab := BndT_Eb_000S9.SegItab_Eb_2120cf.IT.
Definition ENDS : list Z := [758088].
Definition STOPS1 : list Z := [758088] ++ ENDS.
Definition NX0 : nat := 72.
Definition v0 (k : Z) : expr := EAlu Instr.ALU_ADD (EVar 0) (ELit k).
Definition L : expr := EVar 4.
Definition regs0 : list expr := Eval vm_compute in (SegCodec.run (SegCodec.lst SegCodec.sc_E) ",20#$1+$2-80$3$4$5$6$7$2+$2-80$:$;#63$=$>$?$10$11+&6$2?#3#7???8000$2?$24$26$25#44$18$19$2?#7???8000$1<$1=$1>$1?"%pstring).
Definition kn0 : list kentry := Eval vm_compute in (SegCodec.run (SegCodec.lst SegCodec.sc_kentry) ",29%#10000#13?000!##1460?8,8#7???8000!##146100,4#1'$2#7???7?801080#800000000000&$2#20($2-80#80'$24#69<000#7????????>80&$24#8)##7???7000#100000001000$24##180#&6$24#3#7???8000#3#&6+$24#20#3#7???8000#2<#&6+$24#14#3#7???8000#1($24##180)$2-80#80$24##180'$26#69<000#7??????????0&$26#8)##7???7000#100000001000$26##10#&6$26#3#7???8000#2($26##10)$2-80#80$26##10)$24##180$26##10'$2?#69<000#7????????>00&$2?#20,$2?##200($2?##200)##7???7000#100000001000$2?##200(&6$2?#3#7???8000#40!$2?#1?8,8$30'$30#1000#7???????????($30##1)##7???7000#100000001000$30##1)$2?##200$30##1)$2-80#80$2?##200)$2-80#80$30##1)$24##180$2?##200)$24##180$30##1)&6$24#3#7???8000#30&6$2?#3#7???8000#40)$26##10$2?##200)$26##10$30##1)&6$26#3#7???8000#2&6$2?#3#7???8000#40)$2?##200##10000#12?000"%pstring).
Definition ss0 : sym_state := SS 750924 regs0 [] kn0 NX0.
Definition F0 : list SGP.region := [((EAlu Instr.ALU_ADD (EAlu Instr.ALU_SRL (EVar 47) (ELit 3)) (ELit (2147450880))), (18), ELit 1)].
Definition F0L : list SR.region := [((EAlu Instr.ALU_ADD (EAlu Instr.ALU_SRL (EVar 47) (ELit 3)) (ELit (2147450880))), (18), 1)].
Definition BF : nat := 1000.

Definition BR : list SGP.bfact := [].

Definition XSTEP := SGP.xstep_none.
Definition XSTEP2 := SGP.xstep2_none.
Definition AUTO := SGA.auto RSEGS IT X_CPY X_SET X_LEN RO_LO RO_HI BF STOPS1 ENDS A0 F0.
Definition LOADB := SGP.loadbyte IT BR.
Definition BLOCK := SGP.step1 RSEGS IT X_CPY X_SET X_LEN RO_LO RO_HI BF F0 (SR.SBlock STOPS1).
Set Printing Width 1000000. Set Printing Depth 1000000.

Definition ex1 : list SGA.aitem * (Z * sym_state) := Eval vm_compute in (SegCodec.run (SegCodec.sc_pair (SegCodec.lst SegCodec.sc_aitem) (SegCodec.sc_pair SegCodec.sc_Z SegCodec.sc_sstate)) ",1!!,2#;9148#;9148#5=#;9148,20##;7;<8+$2-80$3$4$5$6$7$2+$2-80+$24#18+$2?#90#8$=$>$?$10$11+&6$2?#3#7???8000$2?$24$26$25+$2?#90#8$19$2?#7???8000$1<$1=$1>$1?,,2:!&6$2?#3#7???8012,1#%#10000#13?000!##1460?8,8#7???8000!##146100,4#1'$2#7???7?801080#800000000000&$2#20($2-80#80'$24#69<000#7????????>80&$24#8)##7???7000#100000001000$24##180#&6$24#3#7???8000#3#&6+$24#20#3#7???8000#2<#&6+$24#14#3#7???8000#1($24##180)$2-80#80$24##180'$26#69<000#7??????????0&$26#8)##7???7000#100000001000$26##10#&6$26#3#7???8000#2($26##10)$2-80#80$26##10)$24##180$26##10'$2?#69<000#7????????>00&$2?#20,$2?##200($2?##200)##7???7000#100000001000$2?##200(&6$2?#3#7???8000#40!$2?#1?8,8$30'$30#1000#7???????????($30##1)##7???7000#100000001000$30##1)$2?##200$30##1)$2-80#80$2?##200)$2-80#80$30##1)$24##180$2?##200)$24##180$30##1)&6$24#3#7???8000#30&6$2?#3#7???8000#40)$26##10$2?##200)$26##10$30##1)&6$26#3#7???8000#2&6$2?#3#7???8000#40)$2?##200##10000#12?000,48!"%pstring).
Definition s1 : sym_state := snd (snd ex1).

Definition plan : SGP.splan := SGA.mkplan (fst ex1) (SGP.PEnd 0).
Definition in_foot (b : expr) (k : Z) (w : Z) : bool :=
  existsb (fun r : SR.region => let '(rb, rlo, rlen) := r in (expr_eqb rb b && Z.leb rlo k && Z.leb (k + w) (rlo + rlen))%bool) F0L.
Definition in_kn0 (K : kentry) : bool := existsb (APC.kentry_eqb K) kn0.
Definition SPV : nat := 0%nat.
Definition live (spoff : Z) (b : expr) (k : Z) : bool := (negb (expr_eqb b (EVar SPV)) || Z.leb spoff k)%bool.

Definition cells_of (sF : sym_state) (spoff : Z) : list kentry :=
  List.filter (fun K => match K with
     | KWord (SA b k) w _ => live spoff b k && (in_foot b k (Z.of_nat w) || negb (in_kn0 K))
     | KZero (SA b k) (ELit n) | KFill (SA b k) (ELit n) _ | KBlob (SA b k) (ELit n) _ => live spoff b k && (in_foot b k n || negb (in_kn0 K))
     | KZero (SA b k) _ | KFill (SA b k) _ _ | KBlob (SA b k) _ _ => live spoff b k && (in_foot b k 1 || negb (in_kn0 K))
     | KUnk (SA b k) (ELit n) => live spoff b k && (in_foot b k n || negb (in_kn0 K))
     | KRange _ _ _ | KAlign _ _ => negb (in_kn0 K)
     | _ => false end)%bool (s_know sF).
Definition spoff_of (sF : sym_state) : Z := match nth 2 (s_regs sF) (ELit 0) with EAlu _ (EVar v) (ELit k) => if Nat.eqb v SPV then k else 0 | _ => 0 end.

Definition regs_out0 : list expr := Eval vm_compute in (s_regs s1).
Definition exit_sp_off0 : Z := Eval vm_compute in (spoff_of s1).
Definition cells0 : list kentry := Eval vm_compute in (cells_of s1 exit_sp_off0).
Definition nfresh0 : nat := Eval vm_compute in (s_next s1 - NX0)%nat.
Definition exit_pc0 : Z := Eval vm_compute in (s_pc s1).
Definition ps0 : SR.post_spec := SR.PS 758088 (map (fun i => (i, nth i regs_out0 (ELit 0))) (seq 1 31)) F0L cells0.

Definition SXALL : list sym_state := [].
Definition mkps (st : sym_state) : SR.post_spec :=
  SR.PS (s_pc st) (map (fun i => (i, nth i (s_regs st) (ELit 0))) (seq 1 31)) F0L (cells_of st (spoff_of st)).
Definition PSS : list SR.post_spec := [ps0] ++ map mkps SXALL.
Definition ps := ps0. Definition regs_out := regs_out0. Definition cells := cells0. Definition nfresh := nfresh0.

Lemma cert : SGP.cert_ok RSEGS BndT_Eb_000S9.SegItab_Eb_2120cf.IT X_CPY X_SET X_LEN RO_LO RO_HI BF A0 NX0 BR XSTEP SGP.xstep2_none F0 PSS plan 750924 regs0 kn0 = true.
Proof. apply SegPlanFast.SGF.cert_of_fast. vm_cast_no_check (@eq_refl bool true). Qed.

Definition seg_sound_ax := as0_plan_sound_it BndT_Eb_000S9.SegItab_Eb_2120cf.IT BndT_Eb_000S9.SegItab_Eb_2120cf.IT_sound BF NX0 BR XSTEP F0 PSS plan 750924 regs0 kn0 cert (SGP.xstep_none_ok RSEGS NX0 BR F0).
End LibSegEb_brvTD.
