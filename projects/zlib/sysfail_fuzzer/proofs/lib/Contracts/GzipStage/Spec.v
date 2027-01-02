(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS ZHooksS GzReadM GzReadFuel StrError GzErrorS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Ports.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipState Require Spec.

Definition request := GzStateS.gzst.
Definition result := (Z * request)%type.
Definition program := ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS result.
Inductive task := Refill | Inspect | Fetch (fuel : nat).
Definition model k (g : request) : program := fun hooks =>
  match k with
  | Refill => GzReadM.gz_avail_m StrError.strerror_m (@GzErrorS.gz_error_h) hooks g
  | Inspect => GzReadFuel.rd_look StrError.strerror_m hooks g
  | Fetch f => GzReadM.gz_fetch_m StrError.strerror_m (@GzErrorS.gz_error_h)
      (@GzReadFuel.rd_look StrError.strerror_m) (@GzReadFuel.rd_decomp StrError.strerror_m f) hooks f g
  end.
Definition enough (f : nat) := (GzReadM.GZ_RD_FUEL <= f)%nat.

(* Fuel is quantified after the handle and two scratch arguments in the
   machine statements. It indexes the model and is not a machine input. *)
Ltac at_fuel native f :=
  let rec bind n ty :=
    lazymatch n with
    | O =>
      lazymatch ty with
      | forall fuel : nat, _ -> @?body fuel => exact (body f)
      end
    | S ?m =>
      lazymatch ty with
      | forall x : ?A, @?body x =>
        refine (forall x : A, ltac:(let more := eval cbv beta in (body x) in bind m more))
      end
    end in
  let ty := eval hnf in native in bind 4%nat ty.

Definition layout := @GzipState.Spec.layout request program (fun g => g).
Definition ports := @GzipState.Spec.ports request program (fun g => g).
Definition contract k (L : layout) := Ports.contract (ports L) (model k).
Definition call k (L : layout) := Ports.call (ports L) (model k).
Definition shared k {I : Type} (images : I -> layout) :=
  Ports.shared (model k) (fun i => ports (images i)).
